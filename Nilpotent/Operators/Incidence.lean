module

public import Nilpotent.Averages.TestForms
public import Nilpotent.Operators.SingularValues

/-!
# Incidence
-/

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate
namespace NilpotentActions

variable {X Y U V : Type*} [Fintype X] [Fintype Y]

/-- Each pair of horizontal coordinates has its own bijection between vertical coordinates. -/
def incidenceMatrix (κ : X → Y → U ≃ V) (t : ℝ) (H : X → Y → U → ℂ) :
    Matrix (X × U) (Y × V) ℂ :=
  fun p q => if κ p.1 q.1 p.2 = q.2 then H p.1 q.1 p.2/(t : ℂ) else 0

theorem incidenceMatrix_conjTranspose (κ : X → Y → U ≃ V) (t : ℝ) (H : X → Y → U → ℂ) :
    (incidenceMatrix κ t H)ᴴ = incidenceMatrix (fun y x => (κ x y).symm) t
      (fun y x v => star (H x y ((κ x y).symm v))) := by
  ext ⟨y,v⟩ ⟨x,u⟩
  change star (if κ x y u = v then H x y u/(t : ℂ) else 0) =
    if (κ x y).symm v = u then star (H x y ((κ x y).symm v))/(t : ℂ) else 0
  by_cases h : κ x y u = v
  · subst v
    simp
  · have h' : (κ x y).symm v ≠ u := fun he => h ((κ x y).apply_symm_apply v ▸ congrArg (κ x y) he.symm)
    simp [h,h']

theorem incidenceMatrix_apply [Fintype V] (κ : X → Y → U ≃ V) (t : ℝ)
    (H : X → Y → U → ℂ) (f : Y × V → ℂ) (x : X) (u : U) :
    ((incidenceMatrix κ t H).mulVec f) (x,u) =
      ∑ y, H x y u/(t : ℂ)*f (y,κ x y u) := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  simp [incidenceMatrix,ite_mul,eq_comm]

theorem weightedIncidence_conjTranspose (κ : X → Y → U ≃ V) (t : ℝ)
    (H : X → Y → U → ℂ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (weightedEntryMatrix (fun _ => r) (fun _ => s) (incidenceMatrix κ t H))ᴴ =
      ((r/s : ℝ) : ℂ) • weightedEntryMatrix (fun _ => s) (fun _ => r)
        (incidenceMatrix (fun y x => (κ x y).symm) t (fun y x v => star (H x y ((κ x y).symm v)))) := by
  ext p q
  have he := congrFun (congrFun (incidenceMatrix_conjTranspose κ t H) p) q
  change star (incidenceMatrix κ t H q p) = _ at he
  let T := incidenceMatrix (fun y x => (κ x y).symm) t (fun y x v => star (H x y ((κ x y).symm v))) p q
  change star (((Real.sqrt r : ℂ)/(Real.sqrt s : ℂ))*incidenceMatrix κ t H q p) =
    ((r/s : ℝ) : ℂ)*(((Real.sqrt s : ℂ)/(Real.sqrt r : ℂ))*T)
  have hReal : star ((Real.sqrt r : ℂ)/(Real.sqrt s : ℂ)) = (Real.sqrt r : ℂ)/(Real.sqrt s : ℂ) := by
    simp [Complex.star_def]
  rw [star_mul,hReal,he]
  change T*((Real.sqrt r : ℂ)/(Real.sqrt s : ℂ)) = _
  rw [Complex.ofReal_div]
  have hr' : (Real.sqrt r : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hr).ne'
  have hs' : (Real.sqrt s : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hs).ne'
  have er : (Real.sqrt r : ℂ)^2 = r := by rw [← Complex.ofReal_pow,Real.sq_sqrt hr.le]
  have es : (Real.sqrt s : ℂ)^2 = s := by rw [← Complex.ofReal_pow,Real.sq_sqrt hs.le]
  rw [← er,← es]
  field_simp

theorem incidenceMatrix_opNorm [Fintype U] [Fintype V] (κ : X → Y → U ≃ V)
    {t H₀ : ℝ} (ht : 0 < t) (hH₀ : 0 ≤ H₀) (hX : (Fintype.card X : ℝ) ≤ t)
    (hY : (Fintype.card Y : ℝ) ≤ t) (H : X → Y → U → ℂ) (hH : ∀ x y u, ‖H x y u‖ ≤ H₀) :
    ‖(incidenceMatrix κ t H).toEuclideanLin.toContinuousLinearMap‖ ≤ H₀ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hH₀
  intro f
  let A := (incidenceMatrix κ t H).toEuclideanLin
  change ‖A f‖ ≤ H₀*‖f‖
  have hAy (x : X) (u : U) : A f (x,u) = ∑ y, H x y u/(t : ℂ)*f (y,κ x y u) :=
    incidenceMatrix_apply κ t H f x u
  have hC (x : X) (u : U) : ‖A f (x,u)‖^2 ≤
      (Fintype.card Y : ℝ)*(H₀/t)^2*∑ y, ‖f (y,κ x y u)‖^2 := by
    rw [hAy]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
    have hCS := sum_mul_sq_le_sq_mul_sq (R := ℝ) univ (fun _ : Y => 1)
      (fun y => ‖H x y u/(t : ℂ)*f (y,κ x y u)‖)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hCS
    refine hCS.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [mul_sum]
    apply sum_le_sum
    intro y _
    rw [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg ht.le,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (hH x y u) ht.le) _) (by positivity)
  have hSum (x : X) : ∑ u : U, ∑ y : Y, ‖f (y,κ x y u)‖^2 = ‖f‖^2 := by
    rw [sum_comm,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro y _
    exact (κ x y).sum_comp (fun v => ‖f (y,v)‖^2)
  have hSq : ‖A f‖^2 ≤ (H₀*‖f‖)^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
    refine (sum_le_sum fun x _ => sum_le_sum fun u _ => hC x u).trans ?_
    simp_rw [← mul_sum,hSum]
    rw [sum_const,nsmul_eq_mul,card_univ,mul_pow]
    calc
      _ = ((Fintype.card X : ℝ)*(Fintype.card Y : ℝ)/t^2)*(H₀^2*‖f‖^2) := by
        field_simp
        <;> ring
      _ ≤ 1*(H₀^2*‖f‖^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_one (by positivity),pow_two]
        exact mul_le_mul hX hY (Nat.cast_nonneg _) ht.le
      _ = _ := one_mul _
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hSq

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate
namespace NilpotentActions

variable {X Y Z U V : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]

/-- The same entry formula also applies to independent finite windows containing each image. -/
def finiteIncidenceEntries (κ : X → Y → U → V) (t : ℝ) (J : X → Y → U → ℂ) :
    Matrix (X × U) (Y × V) ℂ :=
  fun p q => if κ p.1 q.1 p.2 = q.2 then J p.1 q.1 p.2/(t : ℂ) else 0

theorem finiteIncidenceEntries_mul (κ : X → Y → U → V) (t : ℝ) (J : X → Y → U → ℂ)
    (A : Matrix (Y × V) Z ℂ) (x : X) (u : U) (z : Z) :
    (finiteIncidenceEntries κ t J * A) (x,u) z =
      ∑ y, (J x y u/(t : ℂ))*A (y,κ x y u) z := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  simp [finiteIncidenceEntries,ite_mul,eq_comm]

set_option maxHeartbeats 600000 in
theorem traceForm [DecidableEq Z] (κ : X → Y → U → V) {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (t : ℝ) (P : Matrix (X × U) Z ℂ) (J : X → Y → U → ℂ)
    (S : Matrix (Y × V) Z ℂ) (D : Z → ℂ) :
    Matrix.trace ((weightedKernelMatrix (fun _ => r) (fun _ => c) P)ᴴ *
      (finiteIncidenceEntries κ t J * weightedKernelMatrix (fun _ => r) (fun _ => c) S) * diagonal D) =
      ((r*c : ℝ) : ℂ)/(t : ℂ) * (∑ x, ∑ y, ∑ z, ∑ u,
        star (P (x,u) z)*J x y u*S (y,κ x y u) z*D z) := by
  let P' := weightedKernelMatrix (fun _ => r) (fun _ => c) P
  let S' := weightedKernelMatrix (fun _ => r) (fun _ => c) S
  let T := finiteIncidenceEntries κ t J * S'
  have hDiag (z : Z) : (P'ᴴ*T*diagonal D) z z =
      (∑ x, ∑ u, star (P' (x,u) z)*(∑ y, (J x y u/(t : ℂ))*S' (y,κ x y u) z))*D z := by
    rw [Matrix.mul_diagonal,Matrix.mul_apply,Fintype.sum_prod_type]
    congr 1
    apply sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
    rw [Matrix.conjTranspose_apply]
    unfold T
    rw [finiteIncidenceEntries_mul]
  change (∑ z, (P'ᴴ*T*diagonal D) z z) = _
  simp_rw [hDiag]
  simp_rw [sum_mul]
  have hSwap (f : X → Y → Z → U → ℂ) :
      (∑ z, ∑ x, ∑ u, ∑ y, f x y z u) = ∑ x, ∑ y, ∑ z, ∑ u, f x y z u := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    calc
      _ = ∑ z, ∑ y, ∑ u, f x y z u := sum_congr rfl (fun _ _ => sum_comm)
      _ = _ := sum_comm
  rw [← hSwap (fun x y z u => star (P (x,u) z)*J x y u*S (y,κ x y u) z*D z)]
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  rw [mul_sum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [P',S',weightedKernelMatrix,weightRoot,star_mul,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul]
  have er : (Real.sqrt r : ℂ)*(Real.sqrt r : ℂ) = r := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt hr]
  have ec : (Real.sqrt c : ℂ)*(Real.sqrt c : ℂ) = c := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt hc]
  rw [show (r : ℂ) = _ from er.symm,show (c : ℂ) = _ from ec.symm]
  ring

end NilpotentActions

namespace NilpotentActions

open scoped Classical ComplexConjugate

def Geometry.incidenceOutputWindow {ν : Type} (A : Geometry ν) (V : Finset ν) (t : ℕ) (a : Origins) : Finset ν :=
  (univ : Finset (Fin t × Fin t × V)).image fun p =>
    A.shift (a.1+(p.1.val : ℤ)) (a.2.1+(p.2.1.val : ℤ)) p.2.2.val

def Geometry.incidenceWindowMap {ν : Type} (A : Geometry ν) (V : Finset ν) (t : ℕ) (a : Origins)
    (i j : Fin t) (u : V) : A.incidenceOutputWindow V t a :=
  ⟨A.shift (a.1+(i.val : ℤ)) (a.2.1+(j.val : ℤ)) u.val,
    mem_image.mpr ⟨(i,j,u),mem_univ _,rfl⟩⟩

theorem traceForm_wideForm {ν : Type} (A : Geometry ν) (V : Finset ν) (t : ℕ) (a : Origins)
    (P H S : Kernel ν) {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    let P' : Matrix (Fin t × V) (Fin t) ℂ := Matrix.of fun p l =>
      P (a.1+(p.1.val : ℤ)) (a.2.2+(l.val : ℤ)) p.2.val
    let S' : Matrix (Fin t × A.incidenceOutputWindow V t a) (Fin t) ℂ := Matrix.of fun p l =>
      S (a.2.1+(p.1.val : ℤ)) (a.2.2+(l.val : ℤ)) p.2.val
    let H' (i j : Fin t) (u : V) := H (a.1+(i.val : ℤ)) (a.2.1+(j.val : ℤ)) u.val *
      sign A.d t i.val * sign 1 t j.val
    let D (l : Fin t) := sign 1 t l.val
    Matrix.trace ((weightedKernelMatrix (fun _ => r) (fun _ => c) P')ᴴ *
      (finiteIncidenceEntries (A.incidenceWindowMap V t a) t H' *
        weightedKernelMatrix (fun _ => r) (fun _ => c) S') * diagonal D) =
      ((r*c : ℝ) : ℂ)*wideForm A V t a P H S := by
  dsimp only
  refine (traceForm (A.incidenceWindowMap V t a) hr hc (t : ℝ)
    (Matrix.of fun (p : Fin t × V) (l : Fin t) => P (a.1+(p.1.val : ℤ)) (a.2.2+(l.val : ℤ)) p.2.val)
    (fun (i j : Fin t) (u : V) => H (a.1+(i.val : ℤ)) (a.2.1+(j.val : ℤ)) u.val *
      sign A.d t i.val * sign 1 t j.val)
    (Matrix.of fun (p : Fin t × A.incidenceOutputWindow V t a) (l : Fin t) =>
      S (a.2.1+(p.1.val : ℤ)) (a.2.2+(l.val : ℤ)) p.2.val) (fun l : Fin t => sign 1 t l.val)).trans ?_
  unfold wideForm form
  simp only [Geometry.incidenceWindowMap,Matrix.of_apply]
  let F (i j l : ℕ) (u : ν) : ℂ :=
    star (P (a.1+(i : ℤ)) (a.2.2+(l : ℤ)) u)*H (a.1+(i : ℤ)) (a.2.1+(j : ℤ)) u*
      S (a.2.1+(j : ℤ)) (a.2.2+(l : ℤ)) (A.shift (a.1+(i : ℤ)) (a.2.1+(j : ℤ)) u)*
        sign A.d t i*sign 1 t j*sign 1 t l
  have hF (i j l : Fin t) (u : V) :
      star (P (a.1+(i.val : ℤ)) (a.2.2+(l.val : ℤ)) u.val)*
        (H (a.1+(i.val : ℤ)) (a.2.1+(j.val : ℤ)) u.val*sign A.d t i.val*sign 1 t j.val)*
        S (a.2.1+(j.val : ℤ)) (a.2.2+(l.val : ℤ))
          (A.shift (a.1+(i.val : ℤ)) (a.2.1+(j.val : ℤ)) u.val)*sign 1 t l.val = F i.val j.val l.val u.val := by
    unfold F
    ring
  simp_rw [hF]
  have hSum : (∑ i : Fin t, ∑ j : Fin t, ∑ l : Fin t, ∑ u : V, F i.val j.val l.val u.val) =
      ∑ i ∈ range t, ∑ j ∈ range t, ∑ l ∈ range t, ∑ u ∈ V, F i j l u := by
    simp only [Finset.univ_eq_attach,Finset.sum_attach]
    simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [hSum,div_eq_mul_inv,mul_assoc]
  congr 2

end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

section Extension

universe u
variable {E F E' F' : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']

def windowExtension (e : E →ₗᵢ[ℂ] E') (f : F →ₗᵢ[ℂ] F') (A : E →ₗ[ℂ] F) : E' →ₗ[ℂ] F' :=
  f.toLinearMap ∘ₗ A ∘ₗ e.toLinearMap.adjoint

theorem windowExtension_apply (e : E →ₗᵢ[ℂ] E') (f : F →ₗᵢ[ℂ] F') (A : E →ₗ[ℂ] F) (x : E) :
    windowExtension e f A (e x) = f (A x) := by
  have he := LinearMap.congr_fun e.adjoint_comp_self' x
  change e.toLinearMap.adjoint (e x) = x at he
  change f (A (e.toLinearMap.adjoint (e x))) = _
  rw [he]

theorem windowExtension_adjoint (e : E →ₗᵢ[ℂ] E') (f : F →ₗᵢ[ℂ] F') (A : E →ₗ[ℂ] F) :
    (windowExtension e f A).adjoint = windowExtension f e A.adjoint := by
  simp only [windowExtension,LinearMap.adjoint_comp,LinearMap.adjoint_adjoint,LinearMap.comp_assoc]

theorem windowExtension_singular_pair (e : E →ₗᵢ[ℂ] E') (f : F →ₗᵢ[ℂ] F') (A : E →ₗ[ℂ] F)
    (x : E) (y : F) (s : ℝ) (hx : A x = (s : ℂ) • y) (hy : A.adjoint y = (s : ℂ) • x) :
    windowExtension e f A (e x) = (s : ℂ) • f y ∧
      (windowExtension e f A).adjoint (f y) = (s : ℂ) • e x := by
  rw [windowExtension_apply,windowExtension_adjoint,windowExtension_apply,hx,hy,map_smul,map_smul]
  exact ⟨rfl,rfl⟩

theorem windowExtension_compress (e : E →ₗᵢ[ℂ] E') (f : F →ₗᵢ[ℂ] F') (A : E →ₗ[ℂ] F) :
    f.toLinearMap.adjoint ∘ₗ windowExtension e f A ∘ₗ e.toLinearMap = A := by
  ext x
  change f.toLinearMap.adjoint (windowExtension e f A (e x)) = A x
  rw [windowExtension_apply]
  exact LinearMap.congr_fun f.adjoint_comp_self' (A x)

theorem windowExtension_rank (e : E →ₗᵢ[ℂ] E') (f : F →ₗᵢ[ℂ] F') (A : E →ₗ[ℂ] F) :
    (windowExtension e f A).rank = A.rank := by
  apply le_antisymm
  · unfold windowExtension
    exact (LinearMap.rank_comp_le_right _ _).trans (LinearMap.rank_comp_le_left _ _)
  · calc
      A.rank = (f.toLinearMap.adjoint ∘ₗ windowExtension e f A ∘ₗ e.toLinearMap).rank := by rw [windowExtension_compress]
      _ ≤ _ := (LinearMap.rank_comp_le_right _ _).trans (LinearMap.rank_comp_le_left _ _)

theorem windowExtension_norm (e : E →ₗᵢ[ℂ] E') (f : F →ₗᵢ[ℂ] F') (A : E →ₗ[ℂ] F) :
    ‖(windowExtension e f A).toContinuousLinearMap‖ = ‖A.toContinuousLinearMap‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    change ‖f (A (e.toLinearMap.adjoint x))‖ ≤ _
    rw [f.norm_map]
    refine (A.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have he := e.toLinearMap.adjoint.toContinuousLinearMap.le_opNorm x
    rw [LinearMap.adjoint_toContinuousLinearMap,ContinuousLinearMap.adjoint.norm_map] at he
    refine he.trans ?_
    have h₁ : ‖e.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by rw [one_mul]; exact (e.norm_map y).le
    exact (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans_eq (one_mul _)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have h := (windowExtension e f A).toContinuousLinearMap.le_opNorm (e x)
    change ‖windowExtension e f A (e x)‖ ≤ _ at h
    rw [windowExtension_apply,f.norm_map,e.norm_map] at h
    exact h

theorem windowExtension_trace (e : E →ₗᵢ[ℂ] E') (f : F →ₗᵢ[ℂ] F') (A B : E →ₗ[ℂ] F) :
    LinearMap.trace ℂ E' ((windowExtension e f B).adjoint ∘ₗ windowExtension e f A) =
      LinearMap.trace ℂ E (B.adjoint ∘ₗ A) := by
  have h : (windowExtension e f B).adjoint ∘ₗ windowExtension e f A =
      e.toLinearMap ∘ₗ (B.adjoint ∘ₗ A) ∘ₗ e.toLinearMap.adjoint := by
    rw [windowExtension_adjoint]
    ext x
    change e (B.adjoint (f.toLinearMap.adjoint (f (A (e.toLinearMap.adjoint x))))) =
      e (B.adjoint (A (e.toLinearMap.adjoint x)))
    have hf := LinearMap.congr_fun f.adjoint_comp_self' (A (e.toLinearMap.adjoint x))
    rw [show f.toLinearMap.adjoint (f (A (e.toLinearMap.adjoint x))) = _ from hf]
    rfl
  rw [h,← LinearMap.trace_comp_comm',LinearMap.comp_assoc e.toLinearMap e.toLinearMap.adjoint,
    e.adjoint_comp_self']
  rfl

end Extension

section MeasurableWindows

variable {Ω R Z K : Type*} [MeasurableSpace Ω] [Countable R] [Countable Z] [MeasurableSpace K]

theorem measurableSet_window_eq {R : Type*} [Countable R] (s : Ω → Finset R)
    (h : ∀ i, MeasurableSet {ω | i ∈ s ω}) (S : Finset R) : MeasurableSet {ω | s ω = S} := by
  classical
  have he : {ω | s ω = S} = ⋂ i : R, if i ∈ S then {ω | i ∈ s ω} else {ω | i ∈ s ω}ᶜ := by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_iInter]
    constructor
    · intro hs i
      subst S
      by_cases hi : i ∈ s ω <;> simp [hi]
    · intro hs
      ext i
      by_cases hi : i ∈ S <;> simpa [hi] using hs i
  rw [he]
  exact MeasurableSet.iInter fun i => by split <;> [exact h i; exact (h i).compl]

theorem measurable_of_finite_windows (s : Ω → Finset R) (t : Ω → Finset Z)
    (hs : ∀ i, MeasurableSet {ω | i ∈ s ω}) (ht : ∀ j, MeasurableSet {ω | j ∈ t ω})
    (f : Finset R → Finset Z → Ω → K) (hf : ∀ S T, Measurable (f S T)) :
    Measurable (fun ω => f (s ω) (t ω) ω) := by
  intro A hA
  have he : (fun ω => f (s ω) (t ω) ω) ⁻¹' A = ⋃ p : Finset R × Finset Z,
      ({ω | s ω = p.1} ∩ {ω | t ω = p.2}) ∩ f p.1 p.2 ⁻¹' A := by
    ext ω
    constructor
    · intro hω
      exact Set.mem_iUnion.mpr ⟨(s ω,t ω),⟨⟨rfl,rfl⟩,hω⟩⟩
    · intro hω
      obtain ⟨p,⟨hp,hq⟩,hm⟩ := Set.mem_iUnion.mp hω
      change s ω = p.1 at hp
      change t ω = p.2 at hq
      change f (s ω) (t ω) ω ∈ A
      rw [hp,hq]
      exact hm
  rw [he]
  exact MeasurableSet.iUnion fun p =>
    ((measurableSet_window_eq s hs p.1).inter (measurableSet_window_eq t ht p.2)).inter (hf _ _ hA)

end MeasurableWindows
end NilpotentActions
end
