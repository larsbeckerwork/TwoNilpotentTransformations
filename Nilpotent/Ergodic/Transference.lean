module

public import Nilpotent.Averages.Discretization
public import Nilpotent.Averages.TestForms
public import Nilpotent.Ergodic.Sampling
public import Nilpotent.Geometry.Gauge
public import Nilpotent.Groups.UniversalProperty

/-!
# Transference
-/

@[expose] public section

noncomputable section
open Finset
namespace NilpotentActions

def levelCells (D t : ℕ) (gamma : Origins) : Finset Origins :=
  gridCover D gamma.1 t ×ˢ (gridCover D gamma.2.1 t ×ˢ gridCover D gamma.2.2 t)

def levelTriples (D L K C₀ : ℕ) (gamma : Origins) (k : ℕ) : Finset Triple := by
  classical
  exact ((levelCells D (scale L K k) gamma).map ⟨fun p => (k,p), fun _ _ h => congrArg Prod.snd h⟩).filter
    (Allowed L K C₀ gamma)

theorem levelTriples_level {D L K C₀ : ℕ} {gamma : Origins} {k : ℕ} {h : Triple}
    (hh : h ∈ levelTriples D L K C₀ gamma k) : h.1 = k := by
  classical
  obtain ⟨p,_,rfl⟩ := mem_map.mp (mem_filter.mp hh).1
  rfl

private theorem originFormSum_eq_sum_levelTriples {ν : Type} (A : Geometry ν)
    {D L K C₀ k : ℕ} (hk : k ≤ K) (gamma : Origins) (c : ℤ → ℝ) (P H S : Kernel ν)
    (hc : ∀ w : ℤ, (C₀ : ℤ)*scale L K k < |w| → c w = 0) :
    originFormSum A D (scale L K k) gamma c P H S =
      ∑ h ∈ levelTriples D L K C₀ gamma k,
        let a := grid gamma (scale L K k) h
        (c (a.1+a.2.1+a.2.2) : ℂ)*form A D (scale L K k) a P H S := by
  classical
  let t := scale L K k
  let cells := levelCells D t gamma
  let e : Origins ↪ Triple := ⟨fun p => (k,p), fun _ _ h => congrArg Prod.snd h⟩
  let F (h : Triple) := let a := grid gamma t h; (c (a.1+a.2.1+a.2.2) : ℂ)*form A D t a P H S
  change originFormSum A D t gamma c P H S = ∑ h ∈ (cells.map e).filter (Allowed L K C₀ gamma), F h
  refine Eq.trans ?_ (sum_subset (filter_subset (Allowed L K C₀ gamma) (cells.map e)) ?_).symm
  · rw [sum_map]
    simp only [originFormSum, cells, levelCells, sum_product, F, e, Function.Embedding.coeFn_mk, grid]
    rfl
  · intro h hh hn
    obtain ⟨p,_,rfl⟩ := mem_map.mp hh
    have hbad : ¬ |(grid gamma t (k,p)).1+(grid gamma t (k,p)).2.1+(grid gamma t (k,p)).2.2| ≤ (C₀ : ℤ)*t := by
      intro he
      exact hn (mem_filter.mpr ⟨hh, hk, he⟩)
    change F (k,p) = 0
    simp [F,hc _ (lt_of_not_ge hbad)]

/-- All levels for one origin use the same family of tests in the testing estimate. -/
theorem norm_originFormSum_levels_le {ν : Type} {A : Geometry ν} {D L K C₀ : ℕ} (gamma : Origins)
    {c : ℕ → ℤ → ℝ} {M b : ℝ} (hM : 0 ≤ M)
    {P S : Kernel ν} {H : ℕ → Kernel ν} (htest : CostLE A D L K C₀ P S H b)
    (hsize : ∀ k ≤ K, ∀ w, ‖c k w‖ ≤ M)
    (hsupp : ∀ k ≤ K, ∀ w : ℤ, (C₀ : ℤ)*scale L K k < |w| → c k w = 0) :
    ‖∑ k ∈ range (K+1), originFormSum A D (scale L K k) gamma (c k) P (H k) S‖ ≤ M*b := by
  classical
  let R := (range (K+1)).biUnion (levelTriples D L K C₀ gamma)
  have hR (h : Triple) (hh : h ∈ R) : Allowed L K C₀ gamma h := by
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hh
    exact (mem_filter.mp hk).2
  have hdis : ∀ k ∈ range (K+1), ∀ l ∈ range (K+1), k ≠ l →
      Disjoint (levelTriples D L K C₀ gamma k) (levelTriples D L K C₀ gamma l) := by
    intro k _ l _ hkl
    rw [disjoint_left]
    exact fun h hk hl => hkl ((levelTriples_level hk).symm.trans (levelTriples_level hl))
  let W (h : Triple) := let a := grid gamma (scale L K h.1) h
    (c h.1 (a.1+a.2.1+a.2.2) : ℂ)*form A D (scale L K h.1) a P (H h.1) S
  have he : (∑ k ∈ range (K+1), originFormSum A D (scale L K k) gamma (c k) P (H k) S) = ∑ h ∈ R, W h := by
    dsimp only [R]
    rw [sum_biUnion hdis]
    apply sum_congr rfl
    intro k hk
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [originFormSum_eq_sum_levelTriples A hk' gamma (c k) P (H k) S (hsupp k hk')]
    apply sum_congr rfl
    intro h hh
    simp only [W,levelTriples_level hh]
  rw [he]
  refine (norm_sum_le _ _).trans (?_ : (∑ h ∈ R, ‖W h‖) ≤ M*b)
  calc
    _ ≤ ∑ h ∈ R, M*‖form A D (scale L K h.1) (grid gamma (scale L K h.1) h) P (H h.1) S‖ := by
      apply sum_le_sum
      intro h hh
      simp only [W,norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hsize h.1 (hR h hh).1 _) (norm_nonneg _)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (htest gamma R hR) hM

def gridIncrementPairing {ν : Type} (A : Geometry ν) (D m t : ℕ) (f : ℝ → ℝ) (P H S : Kernel ν) : ℂ :=
  let I : Finset ℤ := Icc (-(D : ℤ)) D
  ∑ p ∈ I ×ˢ (I ×ˢ I),
    let w := p.1+p.2.1+p.2.2
    edgeKernel A D P H S p.1 p.2.1 p.2.2 *
      ((binIntegral (dilationDensity (((m+1 : ℕ) : ℝ)*t) f) w -
        binIntegral (dilationDensity ((m : ℝ)*t) f) w : ℝ) : ℂ)

/-- Averaging a whole collection of tested increments costs one bound for all levels. -/
theorem norm_gridIncrementPairing_levels_le {ν : Type} {A : Geometry ν} {D L K C₀ T m : ℕ}
    (hm : 0 < m) (hT : 0 < T)
    (hscale : ∀ k ≤ K, let t := scale L K k; 0 < t ∧ t ∣ T ∧ 2^A.d ∣ t ∧ 2 ∣ t)
    (C : CompactFunctional) {f : ℝ → ℝ} (hf : ∀ x, f x = C.eval (fun y => probabilityBoxSpline A.d (x-y)))
    (hfi : MeasureTheory.Integrable f MeasureTheory.volume) {M b : ℝ} (hM : 0 ≤ M)
    (hi : MeasureTheory.Integrable (splinePrimitive A.d m C) MeasureTheory.volume)
    (hρ : ∀ x, ‖splinePrimitive A.d m C x‖ ≤ M)
    {P S : Kernel ν} {H : ℕ → Kernel ν} (hp : InBox A D P) (hh : ∀ k ≤ K, InBox A D (H k))
    (htest : CostLE A D L K C₀ P S H b)
    (hsupp : ∀ k ≤ K, ∀ w : ℤ, (C₀ : ℤ)*scale L K k < |w| →
      gridCoefficient (splinePrimitive A.d m C) (scale L K k) w = 0) :
    ‖∑ k ∈ range (K+1), gridIncrementPairing A D m (scale L K k) f P (H k) S‖ ≤ M*b := by
  let Ω := Fin T × Fin T × Fin T
  let g (gamma : Ω) : Origins := (gamma.1.val,gamma.2.1.val,gamma.2.2.val)
  let c (k : ℕ) := gridCoefficient (splinePrimitive A.d m C) (scale L K k)
  let U (k : ℕ) (gamma : Ω) := originFormSum A D (scale L K k) (g gamma) (c k) P (H k) S
  have hlevel (k : ℕ) (hk : k ∈ range (K+1)) :
      gridIncrementPairing A D m (scale L K k) f P (H k) S = (∑ gamma : Ω, U k gamma)/(T : ℂ)^3 := by
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    obtain ⟨ht,htT,hd,h₂⟩ := hscale k hk'
    exact (gridIdentity A D hm ht hT htT hd h₂ C hf hfi hi hρ P (H k) S hp (hh k hk')).symm
  rw [sum_congr rfl hlevel, ← sum_div, sum_comm, norm_div, norm_pow, Complex.norm_natCast]
  have hTr : 0 < (T : ℝ) := by exact_mod_cast hT
  have hv (gamma : Ω) : ‖∑ k ∈ range (K+1), U k gamma‖ ≤ M*b :=
    norm_originFormSum_levels_le (g gamma) hM htest
      (fun k hk w => norm_gridCoefficient_le hi hρ (hscale k hk).1 w) hsupp
  apply (div_le_iff₀ (pow_pos hTr _)).mpr
  refine (norm_sum_le _ _).trans ((sum_le_sum fun gamma _ => hv gamma).trans_eq ?_)
  simp [Ω,nsmul_eq_mul, pow_succ, mul_comm, mul_left_comm, mul_assoc]

theorem mask_inBox {ν : Type} {A : Geometry ν} {D : ℕ} (E : Finset (ℤ × ℤ × ν))
    {H : Kernel ν} (hH : InBox A D H) : InBox A D (mask E H) := by
  classical
  intro x y u
  by_cases h : (x,y,u) ∈ E
  · simp [mask,h]
  · simpa [mask,h] using hH x y u

/-- The exceptional set chosen by testing works for every selector and every normalized bin increment. -/
theorem TestingAt.exists_exceptional_gridIncrement_bound {ν : Type} {A : Geometry ν} {L : ℕ}
    (hTest : TestingAt A L) (C₀ : ℕ) (hC₀ : 1 ≤ C₀) :
    ∃ C > (0 : ℝ), ∀ (D K : ℕ), 1 ≤ D → scale L K 0 ≤ D → ∀ (P S : Kernel ν),
      InBox A D P → InBox A D S → ∀ J : ℝ, 1 ≤ J →
      ∃ E : Finset (ℤ × ℤ × ν), (E.card : ℝ) ≤ C*(D : ℝ)^A.q/J ∧
        ∀ (H : ℕ → Kernel ν), (∀ k ≤ K, InBox A D (H k)) → Vary K H J →
        ∀ (T m : ℕ), 0 < T → 0 < m →
        (∀ k ≤ K, let t := scale L K k; 0 < t ∧ t ∣ T ∧ 2^A.d ∣ t ∧ 2 ∣ t) →
        ∀ (F : CompactFunctional) (f : ℝ → ℝ),
        (∀ x, f x = F.eval (fun y => probabilityBoxSpline A.d (x-y))) →
        MeasureTheory.Integrable f MeasureTheory.volume →
        MeasureTheory.Integrable (splinePrimitive A.d m F) MeasureTheory.volume →
        ∀ M : ℝ, 0 ≤ M → (∀ x, ‖splinePrimitive A.d m F x‖ ≤ M) →
        (∀ k ≤ K, ∀ w : ℤ, (C₀ : ℤ)*scale L K k < |w| →
          gridCoefficient (splinePrimitive A.d m F) (scale L K k) w = 0) →
        ‖∑ k ∈ range (K+1), gridIncrementPairing A D m (scale L K k) f P (mask E (H k)) S‖ ≤
          M*(C*(D : ℝ)^A.q*Real.sqrt J*Real.log (2+J)) := by
  obtain ⟨C,hC,h⟩ := hTest C₀ hC₀
  refine ⟨C,hC,?_⟩
  intro D K hD hK P S hp hs J hJ
  obtain ⟨E,hE,ht⟩ := (h D K hD hK P S hp hs).2 J hJ
  refine ⟨E,hE,?_⟩
  intro H hh hvar T m hT hm hscale F f hf hfi hi M hM hρ hsupp
  exact norm_gridIncrementPairing_levels_le hm hT hscale F hf hfi hM hi hρ hp
    (fun k hk => mask_inBox E (hh k hk)) (ht H hh hvar) hsupp

def edgeAverage {ν : Type} (A : Geometry ν) (D : ℕ) (r : ℝ) (f : ℝ → ℝ)
    (P S : Kernel ν) (x y : ℤ) (u : ν) : ℂ :=
  ∑ z ∈ Icc (-(D : ℤ)) (D : ℤ), star (P x z u)*S y z (A.shift x y u)*
    (binIntegral (dilationDensity r f) (x+y+z) : ℂ)

theorem norm_edgeAverage_le {ν : Type} {A : Geometry ν} {D : ℕ} {r : ℝ} (hr : 0 < r)
    {f : ℝ → ℝ} (hf : MeasureTheory.Integrable f MeasureTheory.volume)
    {P S : Kernel ν} (hp : InBox A D P) (hs : InBox A D S) (x y : ℤ) (u : ν) :
    ‖edgeAverage A D r f P S x y u‖ ≤ ∫ v, |f v| := by
  let I : Finset ℤ := Icc (-(D : ℤ)) D
  let e : ℤ ↪ ℤ := ⟨fun z => x+y+z, fun _ _ h => add_left_cancel h⟩
  unfold edgeAverage
  calc
    _ ≤ ∑ z ∈ I, |binIntegral (dilationDensity r f) (x+y+z)| := by
      apply (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
      simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
      have hP : ‖P x z u‖ ≤ 1 := (hp x z u).1
      have hS : ‖S y z (A.shift x y u)‖ ≤ 1 := (hs y z (A.shift x y u)).1
      exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ hP (norm_nonneg _) hS)
    _ = ∑ w ∈ I.map e, |binIntegral (dilationDensity r f) w| :=
      (sum_map I e (fun w => |binIntegral (dilationDensity r f) w|)).symm
    _ ≤ ∫ v, |dilationDensity r f v| := sum_abs_binIntegral_le _ (integrable_dilationDensity hf hr.ne')
    _ = _ := integral_abs_dilationDensity hr

theorem gridIncrementPairing_eq_edgeDifference {ν : Type} (A : Geometry ν) (D m t : ℕ)
    (f : ℝ → ℝ) (P H S : Kernel ν) :
    gridIncrementPairing A D m t f P H S = ∑ p ∈ incidenceBox A D,
      H p.1 p.2.1 p.2.2 * (edgeAverage A D (((m+1 : ℕ) : ℝ)*t) f P S p.1 p.2.1 p.2.2 -
        edgeAverage A D ((m : ℝ)*t) f P S p.1 p.2.1 p.2.2) := by
  simp only [gridIncrementPairing, incidenceBox, sum_product, edgeKernel, edgeAverage, Complex.ofReal_sub]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro z _
  ring

theorem sum_mesh_indices {V : Type*} [AddCommMonoid V] (K R : ℕ) (F : ℕ → V) :
    (∑ n ∈ range ((K+1)*R), F n) = ∑ i ∈ range R, ∑ k ∈ range (K+1), F (i+(K-k)*R) := by
  have h (a : ℕ) : (∑ n ∈ range (a*R), F n) = ∑ j ∈ range a, ∑ i ∈ range R, F (i+j*R) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
      simp_rw [add_comm (a*R)]
  rw [h,sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_range_reflect]
  exact sum_congr rfl fun k hk => by rw [show K+1-1-k = K-k by omega]

def meshEdgeSample {ν : Type} (A : Geometry ν) (D L M : ℕ) (f : ℝ → ℝ) (P S : Kernel ν)
    (p : ℤ × ℤ × ν) (n : ℕ) : ℂ :=
  edgeAverage A D (meshTime L M n) f P S p.1 p.2.1 p.2.2

def latticeSelectedMax {ν : Type} (A : Geometry ν) (D L M K J : ℕ) (f : ℝ → ℝ) (P S : Kernel ν)
    (p : ℤ × ℤ × ν) : ℝ := OrderedList.selectedMax (R := Fin ((K+1)*meshLength L M+1)) (J := J)
      (fun n => meshEdgeSample A D L M f P S p n.val)

set_option maxHeartbeats 800000 in
theorem latticeSelectedMax_selectors {ν : Type} (A : Geometry ν) (D K J : ℕ) {L M : ℕ}
    (hL : 2 ≤ L) (hM : 0 < M) (f : ℝ → ℝ) (P S : Kernel ν) :
    ∃ H : ℕ → ℕ → Kernel ν, (∀ i k, InBox A D (H i k)) ∧ (∀ i, Vary K (H i) J) ∧
      ∀ p ∈ incidenceBox A D, (latticeSelectedMax A D L M K J f P S p : ℂ) =
        ∑ i ∈ range (meshLength L M), ∑ k ∈ range (K+1),
          H i k p.1 p.2.1 p.2.2 *
            (edgeAverage A D (((M+i+1 : ℕ) : ℝ)*scale L K k) f P S p.1 p.2.1 p.2.2 -
              edgeAverage A D (((M+i : ℕ) : ℝ)*scale L K k) f P S p.1 p.2.1 p.2.2) := by
  classical
  let R := meshLength L M
  let N := (K+1)*R
  let B (p : ℤ × ℤ × ν) := meshEdgeSample A D L M f P S p
  choose o ho using fun p : ℤ × ℤ × ν => OrderedList.selectedMax_attained
    (R := Fin (N+1)) (J := J) (fun n => B p n.val)
  let u (x y : ℤ) (v : ν) : OrderedList ℕ J :=
    let q := o (x,y,v)
    ⟨q.length,fun i => (q.left i).val,fun i => (q.right i).val,q.strict,q.ordered⟩
  let phase (x y : ℤ) (v : ν) (i : Fin (u x y v).length.val) :=
    jumpPhase (B (x,y,v) ((u x y v).right i)-B (x,y,v) ((u x y v).left i))
  let time (i k : ℕ) := i+(K-k)*R
  have htime (i : ℕ) : Antitone (time i) := by
    intro a b hab
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hab _)) _
  have hp (x y : ℤ) (v : ν) (i : Fin (u x y v).length.val) : ‖phase x y v i‖ ≤ 1 :=
    (norm_jumpPhase _).le
  let H (i : ℕ) := orderedSelectorKernel A D J u phase (time i)
  refine ⟨H,fun i k => orderedSelectorKernel_inBox A D J u phase hp (time i) k,
    fun i => orderedSelectorKernel_vary A D J u phase hp (htime i) K,?_⟩
  rintro ⟨x,y,v⟩ hbox
  have hb : |x| ≤ (D : ℤ) ∧ |y| ≤ (D : ℤ) ∧ v ∈ A.vertical D := by
    simpa [incidenceBox,mem_product,mem_Icc,← abs_le] using hbox
  let q := o (x,y,v)
  let a := B (x,y,v)
  have hsum := jumpSelector_sum_consecutive (K := N) a (fun i => (q.left i).val) (fun i => (q.right i).val)
    (fun i => (q.strict i).le) (fun i => Nat.le_of_lt_succ (q.right i).isLt)
  have he : (∑ i, (‖a (q.right i).val-a (q.left i).val‖ : ℂ)) =
      (latticeSelectedMax A D L M K J f P S (x,y,v) : ℂ) := by
    rw [← Complex.ofReal_sum]
    exact_mod_cast (ho (x,y,v))
  rw [← he, ← hsum, sum_mesh_indices K R]
  apply sum_congr rfl
  intro i hi
  have hi' : i < meshLength L M := mem_range.mp hi
  apply sum_congr rfl
  intro k hk
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  have ht : L^(K-k+1) = scale L K k := by unfold scale; congr 1; omega
  have h₁ := meshTime_block hL hM (K-k) i hi'
  have h₂ := meshTime_edge hL hM (K-k) i hi'
  dsimp only [H,time,orderedSelectorKernel]
  rw [ite_eq_left hb]
  change jumpSelector (fun j => (q.left j).val) (fun j => (q.right j).val)
      (fun j => jumpPhase (a (q.right j).val-a (q.left j).val)) (i+(K-k)*R) *
      (a (i+(K-k)*R+1)-a (i+(K-k)*R)) = _
  change _ = jumpSelector (fun j => (q.left j).val) (fun j => (q.right j).val)
      (fun j => jumpPhase (a (q.right j).val-a (q.left j).val)) (i+(K-k)*R) * _
  congr 1
  dsimp [a,B,meshEdgeSample,R]
  rw [h₁,h₂,ht]
  push_cast
  rfl

open scoped Classical in
private theorem sum_masked_edgeDifference {ν : Type} (Q E : Finset (ℤ × ℤ × ν))
    (H : Kernel ν) (a : ℤ × ℤ × ν → ℂ) :
    (∑ p ∈ Q, mask E H p.1 p.2.1 p.2.2 * a p) = ∑ p ∈ Q \ E, H p.1 p.2.1 p.2.2 * a p := by
  classical
  rw [← sum_subset (sdiff_subset : Q \ E ⊆ Q)]
  · apply sum_congr rfl
    rintro ⟨x,y,u⟩ h
    simp [mask,(mem_sdiff.mp h).2]
  · rintro ⟨x,y,u⟩ h hs
    have he : (x,y,u) ∈ E := by by_contra! hn; exact hs (mem_sdiff.mpr ⟨h,hn⟩)
    simp [mask,he]

set_option maxHeartbeats 800000 in
/-- Testing bounds the sum of the selected variations on the lattice mesh, with one exceptional set. -/
theorem latticeMax {ν : Type} {A : Geometry ν} {L M : ℕ} (hL : 2 ≤ L) (hM : 0 < M)
    (hd : 2^A.d ∣ L) (h₂ : 2 ∣ L) (hTest : TestingAt A L) (C₀ : ℕ) (hC₀ : 1 ≤ C₀)
    (F : CompactFunctional) {f : ℝ → ℝ} (hf : ∀ x, f x = F.eval (fun y => probabilityBoxSpline A.d (x-y)))
    (hfi : MeasureTheory.Integrable f MeasureTheory.volume) {B : ℝ} (hB : 0 ≤ B)
    (hρ : ∀ i < meshLength L M,
      MeasureTheory.Integrable (splinePrimitive A.d (M+i) F) MeasureTheory.volume ∧
      ∀ x, ‖splinePrimitive A.d (M+i) F x‖ ≤ B)
    (hsupp : ∀ i < meshLength L M, ∀ t : ℕ, 0 < t → ∀ w : ℤ, (C₀ : ℤ)*t < |w| →
      gridCoefficient (splinePrimitive A.d (M+i) F) t w = 0) :
    ∃ C > (0 : ℝ), ∀ D K J : ℕ, 1 ≤ D → scale L K 0 ≤ D → 1 ≤ J →
      ∀ P S : Kernel ν, InBox A D P → InBox A D S →
      (∑ p ∈ incidenceBox A D, latticeSelectedMax A D L M K J f P S p) ≤
        C*(D : ℝ)^A.q*Real.sqrt J*Real.log (2+J) := by
  classical
  obtain ⟨C,hC,h⟩ := hTest.exists_exceptional_gridIncrement_bound C₀ hC₀
  let R := meshLength L M
  let mass := ∫ x, |f x|
  have hm0 : 0 ≤ mass := MeasureTheory.integral_nonneg fun _ => abs_nonneg _
  let l := Real.log 3
  have hl : 0 < l := Real.log_pos (by norm_num)
  refine ⟨C*((R : ℝ)*B+2*mass/l+1),by positivity,?_⟩
  intro D K J hD hD' hJ P S hp hs
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  obtain ⟨E,hE,hTestE⟩ := h D K hD hD' P S hp hs J hJ'
  obtain ⟨H,hH,hVar,hsel⟩ := latticeSelectedMax_selectors A D K J hL hM f P S
  let Q := incidenceBox A D
  let a := latticeSelectedMax A D L M K J f P S
  let T := scale L K 0
  let G := Real.sqrt (J : ℝ)*Real.log (2+(J : ℝ))
  have hL' : 0 < L := by omega
  have hscale (k : ℕ) (hk : k ≤ K) :
      let t := scale L K k; 0 < t ∧ t ∣ T ∧ 2^A.d ∣ t ∧ 2 ∣ t := by
    have ht : L ∣ scale L K k := by
      simpa [scale] using pow_dvd_pow L (show 1 ≤ K+1-k by omega)
    exact ⟨pow_pos hL' _,pow_dvd_pow L (by omega),hd.trans ht,h₂.trans ht⟩
  have he (i : ℕ) (hi : i ∈ range R) :
      ‖∑ k ∈ range (K+1), gridIncrementPairing A D (M+i) (scale L K k) f P (mask E (H i k)) S‖ ≤
        B*(C*(D : ℝ)^A.q*G) := by
    have hpos : 0 < M+i := by omega
    have hi' := mem_range.mp hi
    have h1 := hTestE (H i) (fun k _ => hH i k) (hVar i) T (M+i) (pow_pos hL' _) hpos hscale F f hf hfi
      (hρ i hi').1 B hB (hρ i hi').2 (fun k hk w hw => hsupp i hi' _ (hscale k hk).1 w hw)
    simpa only [G,mul_assoc] using h1
  have hgood : (∑ p ∈ Q \ E, a p) ≤ (R : ℝ)*B*(C*(D : ℝ)^A.q*G) := by
    have hsum : (↑(∑ p ∈ Q \ E, a p) : ℂ) =
        ∑ i ∈ range R, ∑ k ∈ range (K+1), gridIncrementPairing A D (M+i) (scale L K k) f P (mask E (H i k)) S := by
      classical
      rw [Complex.ofReal_sum]
      have heq (p : ℤ × ℤ × ν) (hp' : p ∈ Q \ E) := hsel p (mem_sdiff.mp hp').1
      rw [sum_congr rfl heq, sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      rw [gridIncrementPairing_eq_edgeDifference, sum_masked_edgeDifference]
    have hnon : 0 ≤ ∑ p ∈ Q \ E, a p := sum_nonneg fun p _ => OrderedList.selectedMax_nonneg _
    calc
      _ = ‖(↑(∑ p ∈ Q \ E, a p) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hnon]
      _ ≤ ∑ i ∈ range R, B*(C*(D : ℝ)^A.q*G) := by
        rw [hsum]
        exact (norm_sum_le _ _).trans (sum_le_sum he)
      _ = _ := by simp [mul_assoc]
  have hG : l ≤ G := by
    have hsqrt : 1 ≤ Real.sqrt (J : ℝ) := Real.one_le_sqrt.mpr hJ'
    have hlog : l ≤ Real.log (2+(J : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
    exact (by simpa using mul_le_mul_of_nonneg_right hsqrt hl.le : l ≤ Real.sqrt (J : ℝ)*l).trans
      (mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _))
  have hbad : (∑ p ∈ Q ∩ E, a p) ≤ 2*mass*C*(D : ℝ)^A.q := by
    have hcap (p : ℤ × ℤ × ν) : a p ≤ 2*J*mass := by
      apply OrderedList.selectedMax_le hm0
      intro i
      have htime : 0 < meshTime L M i.val := (meshTime_start hL hM ▸ Nat.mul_pos hM hL').trans_le
        ((meshTime_strictMono hL hM).monotone (Nat.zero_le _))
      exact norm_edgeAverage_le (by exact_mod_cast htime) hfi hp hs p.1 p.2.1 p.2.2
    have hcard : ((Q ∩ E).card : ℝ) ≤ C*(D : ℝ)^A.q/J :=
      (by exact_mod_cast card_le_card (inter_subset_right : Q ∩ E ⊆ E) : ((Q ∩ E).card : ℝ) ≤ E.card).trans hE
    calc
      _ ≤ ∑ _ ∈ Q ∩ E, 2*(J : ℝ)*mass := sum_le_sum fun p _ => hcap p
      _ = ((Q ∩ E).card : ℝ)*(2*(J : ℝ)*mass) := by simp
      _ ≤ (C*(D : ℝ)^A.q/J)*(2*(J : ℝ)*mass) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by field_simp
  rw [← sum_inter_add_sum_sdiff Q E a]
  have hcd : 0 ≤ C*(D : ℝ)^A.q := by positivity
  have hbadd : 2*mass*C*(D : ℝ)^A.q ≤ (2*mass/l)*(C*(D : ℝ)^A.q)*G := by
    have hdiv : 1 ≤ G/l := (one_le_div hl).mpr hG
    calc
      _ ≤ 2*mass*C*(D : ℝ)^A.q*(G/l) := le_mul_of_one_le_right (by positivity) hdiv
      _ = _ := by ring
  calc
    _ ≤ (2*mass/l)*(C*(D : ℝ)^A.q)*G + (R : ℝ)*B*(C*(D : ℝ)^A.q*G) :=
      add_le_add (hbad.trans hbadd) hgood
    _ ≤ _ := by
      have hnon : 0 ≤ C*(D : ℝ)^A.q*G := mul_nonneg hcd (hl.le.trans hG)
      have hb : (2*mass/l)*(C*(D : ℝ)^A.q)*G + (R : ℝ)*B*(C*(D : ℝ)^A.q*G) ≤
          C*((R : ℝ)*B+2*mass/l+1)*(D : ℝ)^A.q*G := by nlinarith only [hnon]
      simpa only [G,mul_assoc,Nat.cast_add,Nat.cast_ofNat] using hb

private theorem splinePrimitive_control (d : ℕ) {m : ℕ} (hm : 0 < m) (F : CompactFunctional)
    {f : ℝ → ℝ} (hf : ∀ x, f x = F.eval (fun y => probabilityBoxSpline d (x-y)))
    (hfi : MeasureTheory.Integrable f MeasureTheory.volume) {W : ℝ}
    (hs : ∀ x ∉ Set.Icc (0 : ℝ) W, f x = 0)
    (hMom : ∀ k : ℕ, 0 < k → k < d+2 → functionalMoment f k = 0) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ MeasureTheory.Integrable (splinePrimitive d m F) MeasureTheory.volume ∧
      (∀ x ∉ Set.Icc (-A) A, splinePrimitive d m F x = 0) ∧ ∀ x, ‖splinePrimitive d m F x‖ ≤ B := by
  let L := splineDifferenceFunctional d m F
  let p := compactPrimitive L (d+1)
  let q := (∫ t, boxSpline d t)⁻¹
  have he : splinePrimitive d m F = fun x => q*p x := rfl
  obtain ⟨hc,hcomp⟩ := splineDifference_primitive_continuous_compact d hm F hf hfi hs hMom
  obtain ⟨a,b,_,hab⟩ := L.exists_support_interval
  let A := max |a| |b|
  have hA : 0 ≤ A := (abs_nonneg a).trans (le_max_left _ _)
  have hzero (x : ℝ) (hx : x ∉ Set.Icc (-A) A) : splinePrimitive d m F x = 0 := by
    have hsub : Set.Icc a b ⊆ Set.Icc (-A) A := Set.Icc_subset_Icc
      (by linarith [le_max_left |a| |b|,neg_abs_le a]) ((le_abs_self b).trans (le_max_right _ _))
    rw [he]
    change q*p x = 0
    rw [show p x = 0 from compactPrimitive_eq_zero_outside L hab
      (fun k hk => splineDifferenceFunctional_moments d hm F hf hfi hs hMom k (Nat.lt_succ_of_le hk)) x
      (fun h => hx (hsub h)),mul_zero]
  have hcont : Continuous (splinePrimitive d m F) := continuous_const.mul hc
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -A) (b := A)).bddAbove_image
    (f := fun x => ‖splinePrimitive d m F x‖) hcont.norm.continuousOn
  refine ⟨A,max 0 B,hA,le_max_left _ _,(hc.integrable_of_hasCompactSupport hcomp).const_mul q,hzero,?_⟩
  intro x
  by_cases hx : x ∈ Set.Icc (-A) A
  · exact (hB (Set.mem_image_of_mem _ hx)).trans (le_max_right _ _)
  · simp [hzero _ hx]

theorem latticeMax_of_moments {ν : Type} {A : Geometry ν} {L M : ℕ}
    (hL : 2 ≤ L) (hM : 0 < M) (hd : 2^A.d ∣ L) (h₂ : 2 ∣ L) (hTest : TestingAt A L)
    (F : CompactFunctional) {f : ℝ → ℝ} (hf : ∀ x, f x = F.eval (fun y => probabilityBoxSpline A.d (x-y)))
    (hfi : MeasureTheory.Integrable f MeasureTheory.volume) {W : ℝ}
    (hs : ∀ x ∉ Set.Icc (0 : ℝ) W, f x = 0)
    (hMom : ∀ k : ℕ, 0 < k → k < A.d+2 → functionalMoment f k = 0) :
    ∃ C > (0 : ℝ), ∀ D K J : ℕ, 1 ≤ D → scale L K 0 ≤ D → 1 ≤ J →
      ∀ P S : Kernel ν, InBox A D P → InBox A D S →
      (∑ p ∈ incidenceBox A D, latticeSelectedMax A D L M K J f P S p) ≤
        C*(D : ℝ)^A.q*Real.sqrt J*Real.log (2+J) := by
  classical
  let R := meshLength L M
  have h (i : Fin R) := splinePrimitive_control A.d (show 0 < M+i.val by omega) F hf hfi hs hMom
  choose a b ha hb hi hz hn using h
  let A₀ := ∑ i : Fin R, a i
  let B₀ := ∑ i : Fin R, b i
  obtain ⟨C₀,hC⟩ := exists_nat_gt (A₀+4)
  have hC₀ : 1 ≤ C₀ := by
    have hA : 0 ≤ A₀ := sum_nonneg fun i _ => ha i
    have h : (1 : ℝ) ≤ C₀ := by linarith
    exact_mod_cast h
  refine latticeMax hL hM hd h₂ hTest C₀ hC₀ F hf hfi (B := B₀) (sum_nonneg fun i _ => hb i) ?_ ?_
  · intro i hlt
    let j : Fin R := ⟨i,hlt⟩
    exact ⟨hi j,fun x => (hn j x).trans (single_le_sum (f := b) (fun k _ => hb k) (mem_univ j))⟩
  · intro i hlt t ht w hw
    let j : Fin R := ⟨i,hlt⟩
    have hj : a j ≤ A₀ := single_le_sum (f := a) (fun k _ => ha k) (mem_univ j)
    have hw' : (C₀ : ℝ)*(t : ℝ) < |(w : ℝ)| := by exact_mod_cast hw
    have h₁ : (a j+4)*(t : ℝ) ≤ (C₀ : ℝ)*(t : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    exact (gridSupport (ha j) (hi j) (hz j) (hn j) t ht w).2 (h₁.trans_lt hw')

end NilpotentActions
end

noncomputable section
open Finset Multiplicative
open MeasureTheory
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

theorem rowXY_verticalShift (x y : ℤ) (u : M.Vertical (R := ℤ)) :
    M.rowXY ((x,y),M.verticalShift (x,y) u) = M.rowYX ((x,y),u) := by
  let g := M.rowYX ((x,y),u)
  have hx : (M.rowXY.symm g).1 = (x,y) := by
    have hu : M.horizontalHom u.val = 1 := u.property
    change (M.horizontalHom (M.yAxis y*M.xAxis x*u.val)).toAdd = (x,y)
    simp [map_mul,hu,← ofAdd_add,add_comm]
  have h := M.row_switch_eq_verticalShift (x,y) u
  have he : M.rowXY.symm g = ((x,y),M.verticalShift (x,y) u) := Prod.ext hx h
  rw [← he, Equiv.apply_symm_apply]

theorem xAxis_neg_one_pow (w : ℕ) : M.xAxis ((-1 : ℤ)*w) = (M.xAxis (-1 : ℤ))^w := by
  induction w with
  | zero =>
    change M.xAxis (0 : ℤ) = M.origin
    ext i
    simp [coordinateAxis, origin]
  | succ w ih =>
    rw [Nat.cast_succ, mul_add, mul_one, M.xAxis_add, ih, pow_succ]

theorem yAxis_neg_one_pow (w : ℕ) : M.yAxis ((-1 : ℤ)*w) = (M.yAxis (-1 : ℤ))^w := by
  induction w with
  | zero =>
    change M.yAxis (0 : ℤ) = M.origin
    ext i
    simp [coordinateAxis, origin]
  | succ w ih =>
    rw [Nat.cast_succ, mul_add, mul_one, M.yAxis_add, ih, pow_succ]

variable {Ω : Type*}

def transferP (D : ℕ) (π : M.Point ℤ → Equiv.Perm Ω) (G : Ω → ℂ) (p : Ω) :
    Kernel (M.Vertical (R := ℤ)) := by
  classical
  exact fun x z u => if |x| ≤ (D : ℤ) ∧ |z| ≤ (D : ℤ) ∧ u ∈ M.integerVerticalBox D then
    star (G (π (M.sliceYX z (x,u)).val p)) else 0

def transferS (D : ℕ) (π : M.Point ℤ → Equiv.Perm Ω) (F : Ω → ℂ) (p : Ω) :
    Kernel (M.Vertical (R := ℤ)) := by
  classical
  exact fun y z v => if |y| ≤ (D : ℤ) ∧ |z| ≤ (D : ℤ) ∧ v ∈ M.integerVerticalBox D then
    F (π (M.sliceXY z (y,v)).val p) else 0

theorem transferP_inBox (D : ℕ) (π : M.Point ℤ → Equiv.Perm Ω) {G : Ω → ℂ}
    (hG : ∀ p, ‖G p‖ ≤ 1) (p : Ω) : InBox M.geometry D (M.transferP D π G p) := by
  classical
  intro x z u
  by_cases h : |x| ≤ (D : ℤ) ∧ |z| ≤ (D : ℤ) ∧ u ∈ M.integerVerticalBox D
  · simp only [transferP, ite_eq_left h, norm_star]
    exact ⟨hG _,fun _ => h⟩
  · simp [transferP,h]

theorem transferS_inBox (D : ℕ) (π : M.Point ℤ → Equiv.Perm Ω) {F : Ω → ℂ}
    (hF : ∀ p, ‖F p‖ ≤ 1) (p : Ω) : InBox M.geometry D (M.transferS D π F p) := by
  classical
  intro y z v
  by_cases h : |y| ≤ (D : ℤ) ∧ |z| ≤ (D : ℤ) ∧ v ∈ M.integerVerticalBox D
  · simp only [transferS, ite_eq_left h]
    exact ⟨hF _,fun _ => h⟩
  · simp [transferS,h]

theorem transfer_term [MeasurableSpace Ω] {μ : Measure Ω} {U V : Equiv.Perm Ω} {D : ℕ}
    (O : M.OrbitFamily μ U V) (F G : Ω → ℂ) (p : Ω)
    {x y z : ℤ} {u : M.Vertical (R := ℤ)} (hx : |x| ≤ D) (hy : |y| ≤ D) (hz : |z| ≤ D)
    (hu : u ∈ M.integerVerticalBox D) (hv : M.verticalShift (x,y) u ∈ M.integerVerticalBox D) :
    star (M.transferP D O.eval G p x z u)*M.transferS D O.eval F p y z (M.verticalShift (x,y) u) =
      F ((U^(x+y+z)) (O.eval (M.rowYX ((x,y),u)) p)) *
      G ((V^(x+y+z)) (O.eval (M.rowYX ((x,y),u)) p)) := by
  classical
  rw [transferP, ite_eq_left ⟨hx,hz,hu⟩, star_star, transferS, ite_eq_left ⟨hy,hz,hv⟩,
    M.sliceYX_left_shift, M.sliceXY_left_shift, M.rowXY_verticalShift, O.y_shift, O.x_shift]
  change _ * _ = _
  exact mul_comm _ _

theorem latticeGauge_le_of_verticalBox {D : ℕ} {u : M.Vertical (R := ℤ)}
    (hu : u ∈ M.integerVerticalBox D) : M.latticeGauge u.val ≤ (D : ℝ) := by
  unfold latticeGauge
  apply (M.gauge_le_iff _ (Nat.cast_nonneg _)).mpr
  intro i
  change |(u.val.coord i : ℝ)| ≤ (D : ℝ)^M.weight i
  exact_mod_cast (M.mem_integerVerticalBox D u).mp hu i

theorem mem_verticalBox_of_latticeGauge_le {D : ℕ} {u : M.Vertical (R := ℤ)}
    (hu : M.latticeGauge u.val ≤ (D : ℝ)) : u ∈ M.integerVerticalBox D := by
  apply (M.mem_integerVerticalBox D u).mpr
  intro i
  have h := (M.gauge_le_iff _ (Nat.cast_nonneg _)).mp hu i
  change |(u.val.coord i : ℝ)| ≤ (D : ℝ)^M.weight i at h
  exact_mod_cast h

theorem latticeGauge_verticalShift_le {D : ℕ} {x y : ℤ} {u : M.Vertical (R := ℤ)}
    (hx : |x| ≤ D) (hy : |y| ≤ D) (hu : u ∈ M.integerVerticalBox D) :
    M.latticeGauge (M.verticalShift (x,y) u).val ≤ M.gaugeConstant*(4*M.gaugeConstant^2+1)*(D : ℝ) := by
  let C := M.gaugeConstant
  let φ := M.coefficientHom (Int.castRingHom ℝ)
  let X := M.xAxis (x : ℝ)
  let Y := M.yAxis (y : ℝ)
  have hX : M.gauge X ≤ D := by
    unfold X
    rw [M.gauge_coordinateAxis _ M.xWeight]
    exact_mod_cast hx
  have hY : M.gauge Y ≤ D := by
    unfold Y
    rw [M.gauge_coordinateAxis _ M.yWeight]
    exact_mod_cast hy
  have hC : 0 ≤ C := zero_le_one.trans M.one_le_gaugeConstant
  have hxy : M.gauge (X*Y) ≤ 2*C*(D : ℝ) :=
    (M.gauge_mul X Y).trans ((mul_le_mul_of_nonneg_left (add_le_add hX hY) hC).trans_eq (by ring))
  have hyx : M.gauge (Y*X) ≤ 2*C*(D : ℝ) :=
    (M.gauge_mul Y X).trans ((mul_le_mul_of_nonneg_left (add_le_add hY hX) hC).trans_eq (by ring))
  have hU : M.gauge (φ u.val) ≤ D := M.latticeGauge_le_of_verticalBox hu
  change M.gauge (φ ((M.verticalShift (x,y) u).val)) ≤ _
  have he : (M.verticalShift (x,y) u).val =
      (M.xAxis x*M.yAxis y)⁻¹*(M.yAxis y*M.xAxis x)*u.val := by
    change (M.rowSwitchFactor (x,y)).val*u.val = _
    rw [M.rowSwitchFactor_val]
  rw [he]
  have hxφ : φ (M.xAxis x) = X := M.coefficientHom_xAxis (Int.castRingHom ℝ) x
  have hyφ : φ (M.yAxis y) = Y := M.coefficientHom_yAxis (Int.castRingHom ℝ) y
  simp only [map_mul,map_inv,hxφ,hyφ]
  change M.gauge ((X*Y)⁻¹*(Y*X)*φ u.val) ≤ _
  have hP : M.gauge ((X*Y)⁻¹*(Y*X)) ≤ 4*C^2*(D : ℝ) := by
    refine (M.gauge_mul _ _).trans ?_
    rw [M.gauge_inv]
    exact (mul_le_mul_of_nonneg_left (add_le_add hxy hyx) hC).trans_eq (by ring)
  exact (M.gauge_mul _ _).trans ((mul_le_mul_of_nonneg_left (add_le_add hP hU) hC).trans_eq (by ring))

theorem exists_transference_enlargement : ∃ B : ℕ, 3 ≤ B ∧
    ∀ (D : ℕ) {x y : ℤ} {u : M.Vertical (R := ℤ)}, |x| ≤ D → |y| ≤ D →
      u ∈ M.integerVerticalBox D → u ∈ M.integerVerticalBox (B*D) ∧
        M.verticalShift (x,y) u ∈ M.integerVerticalBox (B*D) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (max 3 (M.gaugeConstant*(4*M.gaugeConstant^2+1)))
  have hB₁ : (3 : ℝ) ≤ B := (le_max_left _ _).trans hB.le
  have hB₂ : M.gaugeConstant*(4*M.gaugeConstant^2+1) ≤ (B : ℝ) := (le_max_right _ _).trans hB.le
  refine ⟨B,by exact_mod_cast hB₁,?_⟩
  intro D x y u hx hy hu
  constructor <;> apply M.mem_verticalBox_of_latticeGauge_le
  · rw [Nat.cast_mul]
    exact (M.latticeGauge_le_of_verticalBox hu).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))
  · rw [Nat.cast_mul]
    exact (M.latticeGauge_verticalShift_le hx hy hu).trans (mul_le_mul_of_nonneg_right hB₂ (Nat.cast_nonneg _))

def actionKernelAverage (D : ℕ) (U V : Equiv.Perm Ω) (F G : Ω → ℂ)
    (K : ℤ → ℝ) (p : Ω) : ℂ :=
  ∑ w ∈ Icc (-(D : ℤ)) (D : ℤ),
    F ((U^w) p) * G ((V^w) p) * (K w : ℂ)

/-- The two row kernels give the same binned action average at every point of the smaller box. -/
theorem transferKernels [MeasurableSpace Ω] {μ : Measure Ω} {U V : Equiv.Perm Ω} {B : ℕ} (hB : 3 ≤ B)
    (hV : ∀ (D : ℕ) {x y : ℤ} {u : M.Vertical (R := ℤ)}, |x| ≤ D → |y| ≤ D →
      u ∈ M.integerVerticalBox D → u ∈ M.integerVerticalBox (B*D) ∧
        M.verticalShift (x,y) u ∈ M.integerVerticalBox (B*D))
    (D : ℕ) (O : M.OrbitFamily μ U V) (F G : Ω → ℂ) (p : Ω) {x y : ℤ}
    {u : M.Vertical (R := ℤ)} (hx : |x| ≤ D) (hy : |y| ≤ D) (hu : u ∈ M.integerVerticalBox D)
    (K : ℤ → ℝ) (hs : ∀ w, ¬ |w| ≤ (D : ℤ) → K w = 0) :
    (∑ z ∈ Icc (-((B*D : ℕ) : ℤ)) ((B*D : ℕ) : ℤ),
      star (M.transferP (B*D) O.eval G p x z u)*M.transferS (B*D) O.eval F p y z (M.verticalShift (x,y) u)*
        (K (x+y+z) : ℂ)) = actionKernelAverage D U V F G K (O.eval (M.rowYX ((x,y),u)) p) := by
  classical
  let I : Finset ℤ := Icc (-(D : ℤ)) (D : ℤ)
  let J : Finset ℤ := Icc (-((B*D : ℕ) : ℤ)) ((B*D : ℕ) : ℤ)
  let e : ℤ ↪ ℤ := ⟨fun w => w-(x+y), by intro a b h; change a-(x+y) = b-(x+y) at h; omega⟩
  have h₁ : (D : ℤ) ≤ (B*D : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left D (by omega)
  have h₃ : 3*(D : ℤ) ≤ (B*D : ℕ) := by exact_mod_cast Nat.mul_le_mul_right D hB
  have hsub : I.map e ⊆ J := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
    have hb : |w| ≤ (D : ℤ) := by simpa [I,mem_Icc,← abs_le] using hw
    change w-(x+y) ∈ Icc (-((B*D : ℕ) : ℤ)) ((B*D : ℕ) : ℤ)
    rw [mem_Icc,← abs_le]
    have h₄ : |w-(x+y)| ≤ |w|+(|x|+|y|) := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add_right (abs_add_le _ _) _)
    omega
  let A (z : ℤ) := star (M.transferP (B*D) O.eval G p x z u)*
    M.transferS (B*D) O.eval F p y z (M.verticalShift (x,y) u)*(K (x+y+z) : ℂ)
  have hz (z : ℤ) (hn : z ∉ I.map e) : A z = 0 := by
    have h : ¬ |x+y+z| ≤ (D : ℤ) := by
      intro he
      apply hn
      exact mem_map.mpr ⟨x+y+z,by simpa [I,mem_Icc,← abs_le] using he,
        by change x+y+z-(x+y) = z; ring⟩
    simp [A,hs _ h]
  change (∑ z ∈ J, A z) = _
  rw [← sum_subset hsub (fun z _ hn => hz z hn), sum_map]
  unfold actionKernelAverage
  apply sum_congr rfl
  intro w hw
  have hz' : |e w| ≤ (B*D : ℕ) := by
    have he := hsub (mem_map_of_mem e hw)
    simpa [J,mem_Icc,← abs_le] using he
  have ⟨hu',hv'⟩ := hV D hx hy hu
  unfold A
  rw [M.transfer_term O F G p (hx.trans h₁) (hy.trans h₁) hz' hu' hv']
  have he : x+y+e w = w := by change x+y+(w-(x+y)) = w; ring
  rw [he]

theorem transfer_edgeAverage [MeasurableSpace Ω] {μ : Measure Ω} {U V : Equiv.Perm Ω} {B : ℕ} (hB : 3 ≤ B)
    (hV : ∀ (D : ℕ) {x y : ℤ} {u : M.Vertical (R := ℤ)}, |x| ≤ D → |y| ≤ D →
      u ∈ M.integerVerticalBox D → u ∈ M.integerVerticalBox (B*D) ∧
        M.verticalShift (x,y) u ∈ M.integerVerticalBox (B*D))
    (D : ℕ) (O : M.OrbitFamily μ U V) (F G : Ω → ℂ) (p : Ω) {x y : ℤ}
    {u : M.Vertical (R := ℤ)} (hx : |x| ≤ D) (hy : |y| ≤ D) (hu : u ∈ M.integerVerticalBox D)
    (f : ℝ → ℝ) (r : ℝ) (hs : ∀ w, ¬ |w| ≤ (D : ℤ) → binIntegral (dilationDensity r f) w = 0) :
    edgeAverage M.geometry (B*D) r f (M.transferP (B*D) O.eval G p) (M.transferS (B*D) O.eval F p) x y u =
      actionKernelAverage D U V F G (binIntegral (dilationDensity r f)) (O.eval (M.rowYX ((x,y),u)) p) :=
  M.transferKernels hB hV D O F G p hx hy hu _ hs

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory Multiplicative
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

abbrev verticalIndices := {i : M.Index // i ≠ M.xIndex ∧ i ≠ M.yIndex}

def verticalBoxCoordinates (D : ℕ) : (M.integerVerticalBox D : Type _) ≃
    (∀ i : M.verticalIndices, M.latticeAxisInterval (D : ℝ) i.val) := by
  classical
  have hbound (u : M.Vertical (R := ℤ)) (hu : u ∈ M.integerVerticalBox D) (i : M.Index) :
      u.val.coord i ∈ M.latticeAxisInterval (D : ℝ) i := by
    rw [M.mem_latticeAxisInterval]
    exact_mod_cast (M.mem_integerVerticalBox D u).mp hu i
  let fill (a : ∀ i : M.verticalIndices, M.latticeAxisInterval (D : ℝ) i.val) : M.Point ℤ :=
    ⟨fun i => if h : i ≠ M.xIndex ∧ i ≠ M.yIndex then (a ⟨i,h⟩).val else 0⟩
  have hzero (a : ∀ i : M.verticalIndices, M.latticeAxisInterval (D : ℝ) i.val) :
      M.horizontalHom (fill a) = 1 := by
    change Multiplicative.ofAdd ((fill a).coord M.xIndex,(fill a).coord M.yIndex) = 1
    simp [fill]
  let v (a : ∀ i : M.verticalIndices, M.latticeAxisInterval (D : ℝ) i.val) : M.Vertical (R := ℤ) :=
    ⟨fill a,hzero a⟩
  refine ⟨fun u i => ⟨u.val.val.coord i.val,hbound u.val u.property i.val⟩,fun a => ⟨v a,?_⟩,?_,?_⟩
  · apply (M.mem_integerVerticalBox D _).mpr
    intro i
    change |(fill a).coord i| ≤ _
    by_cases h : i ≠ M.xIndex ∧ i ≠ M.yIndex
    · rw [show (fill a).coord i = (a ⟨i,h⟩).val by simp [fill,h]]
      exact_mod_cast (M.mem_latticeAxisInterval (D : ℝ) i _).mp (a ⟨i,h⟩).property
    · simp only [fill, dite_eq_right h, abs_zero]
      positivity
  · intro u
    apply Subtype.ext
    apply Subtype.ext
    ext i
    have hu := congrArg Multiplicative.toAdd u.val.property
    change (u.val.val.coord M.xIndex,u.val.val.coord M.yIndex) = (0,0) at hu
    rw [Prod.mk.injEq] at hu
    by_cases h : i ≠ M.xIndex ∧ i ≠ M.yIndex
    · simp [v,fill,h]
    · simp only [not_and_or,not_not] at h
      rcases h with rfl | rfl
      · simpa [v,fill] using hu.1.symm
      · simpa [v,fill] using hu.2.symm
  · intro a
    funext i
    rcases i with ⟨i,hi⟩
    apply Subtype.ext
    simp [v,fill,hi]

theorem sum_weight_verticalIndices :
    letI := M.finiteIndex
    letI : Fintype M.verticalIndices := Fintype.ofFinite _
    ∑ i : M.verticalIndices, M.weight i.val = M.homogeneousDimension-2 := by
  classical
  letI := M.finiteIndex
  letI : Fintype M.verticalIndices := Fintype.ofFinite _
  let s : Finset M.Index := (univ.erase M.xIndex).erase M.yIndex
  have hs : s = univ.filter fun i => i ≠ M.xIndex ∧ i ≠ M.yIndex := by
    ext i
    simp [s,and_comm]
  change (∑ i : {i : M.Index // i ≠ M.xIndex ∧ i ≠ M.yIndex}, M.weight i.val) = _
  have h₁ : (∑ i : {i : M.Index // i ≠ M.xIndex ∧ i ≠ M.yIndex}, M.weight i.val) =
      ∑ i ∈ s, M.weight i := by rw [hs,← sum_subtype_eq_sum_filter,subtype_univ]
  have hx := sum_erase_add (univ : Finset M.Index) M.weight (mem_univ M.xIndex)
  have hy := sum_erase_add (univ.erase M.xIndex) M.weight (mem_erase.mpr ⟨M.distinct.symm,mem_univ _⟩)
  rw [M.xWeight] at hx
  rw [M.yWeight] at hy
  change _ + 1 = M.homogeneousDimension at hx
  change (∑ i ∈ s, M.weight i)+1 = _ at hy
  rw [h₁]
  omega

theorem incidenceBox_card_lower {D : ℕ} (hD : 1 ≤ D) :
    (D : ℝ)^M.homogeneousDimension ≤ ((incidenceBox M.geometry D).card : ℝ) := by
  classical
  letI := M.finiteIndex
  letI : Fintype M.verticalIndices := Fintype.ofFinite _
  have hvert : D^(M.homogeneousDimension-2 : ℕ) ≤ (M.integerVerticalBox D).card := by
    have hc := Fintype.card_congr (M.verticalBoxCoordinates D)
    simp only [Fintype.card_coe,Fintype.card_pi] at hc
    rw [hc,← M.sum_weight_verticalIndices,← prod_pow_eq_pow_sum]
    apply prod_le_prod
    intro i _
    have h := (M.latticeAxisInterval_card_bounds (r := D) (by exact_mod_cast hD) i.val).1
    exact_mod_cast h
  have hI : D ≤ (Icc (-(D : ℤ)) (D : ℤ)).card := by rw [Int.card_Icc]; omega
  have hq := M.sum_weight_verticalIndices
  have hq₁ : 2 ≤ M.homogeneousDimension := by
    have hi : ({M.xIndex,M.yIndex} : Finset M.Index) ⊆ univ := subset_univ _
    have hh := sum_le_sum_of_subset_of_nonneg hi (f := M.weight) (fun _ _ _ => Nat.zero_le _)
    simpa [M.distinct,M.xWeight,M.yWeight,homogeneousDimension] using hh
  have hw : D^M.homogeneousDimension ≤ (incidenceBox M.geometry D).card := by
    change _ ≤ ((Icc (-(D : ℤ)) (D : ℤ)) ×ˢ ((Icc (-(D : ℤ)) (D : ℤ)) ×ˢ M.integerVerticalBox D)).card
    rw [card_product,card_product,← Nat.sub_add_cancel hq₁,pow_add,pow_two]
    exact (Nat.mul_le_mul hvert (Nat.mul_le_mul hI hI)).trans_eq (by ac_rfl)
  exact_mod_cast hw

theorem integrate_box_translate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (π : M.Point ℤ → Equiv.Perm Ω) (hπ : ∀ g, Preserves μ (π g)) {D : ℕ}
    {a : Ω → ℝ} (ha : Integrable a μ) {C : ℝ}
    (h : ∀ p, (∑ e ∈ incidenceBox M.geometry D, a (π (M.rowYX ((e.1,e.2.1),e.2.2)) p)) ≤ C) :
    ((incidenceBox M.geometry D).card : ℝ)*(∫ p, a p ∂μ) ≤ C := by
  let Q := incidenceBox M.geometry D
  let b (e : ℤ × ℤ × M.Vertical (R := ℤ)) := π (M.rowYX ((e.1,e.2.1),e.2.2))
  have hb (e) : Preserves μ (b e) := hπ _
  have hi (e) : Integrable (fun p => a (b e p)) μ := (hb e).1.integrable_comp_of_integrable ha
  have he (e) : (∫ p, a (b e p) ∂μ) = ∫ p, a p ∂μ := by
    let e' := Preserves.toMeasurableEquiv (hb e)
    have hep : MeasurePreserving e' μ μ := (hb e).1
    exact hep.integral_comp' a
  calc
    _ = ∑ e ∈ Q, ∫ p, a (b e p) ∂μ := by simp [Q,he]
    _ = ∫ p, ∑ e ∈ Q, a (b e p) ∂μ := (integral_finsetSum _ (fun e _ => hi e)).symm
    _ ≤ ∫ _p, C ∂μ := integral_mono (integrable_finsetSum _ fun e _ => hi e) (integrable_const _) h
    _ = C := by simp

variable [M.AxisLaws]

def actionSelectedMax {Ω : Type*} (D L N K J : ℕ) (U V : Equiv.Perm Ω)
    (F G : Ω → ℂ) (f : ℝ → ℝ) (p : Ω) : ℝ :=
  OrderedList.selectedMax (R := Fin ((K+1)*meshLength L N+1)) (J := J) (fun n =>
    actionKernelAverage D U V F G (binIntegral (dilationDensity (meshTime L N n.val) f)) p)

theorem norm_actionKernelAverage_le {Ω : Type*} (D : ℕ) (U V : Equiv.Perm Ω)
    {F G : Ω → ℂ} (hF : ∀ x, ‖F x‖ ≤ 1) (hG : ∀ x, ‖G x‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} (hf : Integrable f volume) (p : Ω) :
    ‖actionKernelAverage D U V F G (binIntegral (dilationDensity r f)) p‖ ≤ ∫ t, |f t| := by
  unfold actionKernelAverage
  calc
    _ ≤ ∑ w ∈ Icc (-(D : ℤ)) (D : ℤ), |binIntegral (dilationDensity r f) w| := by
      apply (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply mul_le_of_le_one_left (abs_nonneg _)
      exact (mul_le_mul_of_nonneg_left (hG _) (norm_nonneg _)).trans (by simpa using hF ((U^w) p))
    _ ≤ ∫ t, |dilationDensity r f t| := sum_abs_binIntegral_le _ (integrable_dilationDensity hf hr.ne')
    _ = _ := integral_abs_dilationDensity hr

set_option maxHeartbeats 800000 in
/-- Pointwise lattice testing transfers to an integral bound for a probability-preserving action. -/
theorem actionMax {L N : ℕ} (hL : 2 ≤ L) (hN : 0 < N) (hd : 2^d ∣ L) (h₂ : 2 ∣ L)
    (hTest : TestingAt M.geometry L) (kernel : CompactFunctional) {f : ℝ → ℝ}
    (hf : ∀ x, f x = kernel.eval (fun y => probabilityBoxSpline d (x-y)))
    (hfi : Integrable f volume) {W : ℝ} (hs : ∀ x ∉ Set.Icc (0 : ℝ) W, f x = 0)
    (hMom : ∀ k : ℕ, 0 < k → k < d+2 → functionalMoment f k = 0) :
    ∃ C > (0 : ℝ), ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (U V : Equiv.Perm Ω), Preserves μ U → Preserves μ V → M.OrbitFamily μ U V → ∀ (F G : Ω → ℂ),
      Measurable F → Measurable G → (∀ x, ‖F x‖ ≤ 1) → (∀ x, ‖G x‖ ≤ 1) →
      ∀ D K J : ℕ, 1 ≤ D → scale L K 0 ≤ D → 1 ≤ J →
      (∀ n ≤ (K+1)*meshLength L N, ∀ w : ℤ, ¬ |w| ≤ (D : ℤ) →
        binIntegral (dilationDensity (meshTime L N n) f) w = 0) →
      (∫ p, actionSelectedMax D L N K J U V F G f p ∂μ) ≤ C*Real.sqrt J*Real.log (2+J) := by
  classical
  obtain ⟨B,hB,hVertical⟩ := M.exists_transference_enlargement
  obtain ⟨C,hC,h⟩ := latticeMax_of_moments (A := M.geometry) hL hN hd h₂ hTest kernel hf hfi hs hMom
  have hB' : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  refine ⟨C*(B : ℝ)^M.homogeneousDimension,by positivity,?_⟩
  intro Ω _ μ _ U V hU hV O F G hFm hGm hF hG D K J hD hD' hJ hsup
  let a := actionSelectedMax D L N K J U V F G f
  let R := (K+1)*meshLength L N
  let Q := incidenceBox M.geometry D
  let Q' := incidenceBox M.geometry (B*D)
  have hL' : 0 < L := by omega
  have hD₁ : D ≤ B*D := Nat.le_mul_of_pos_left D (by omega)
  have hD₁' : (D : ℤ) ≤ ((B*D : ℕ) : ℤ) := by exact_mod_cast hD₁
  have hQ : Q ⊆ Q' := by
    rintro ⟨x,y,u⟩ hq
    have hq' : |x| ≤ (D : ℤ) ∧ |y| ≤ (D : ℤ) ∧ u ∈ M.integerVerticalBox D := by
      simpa [Q,incidenceBox,mem_product,mem_Icc,← abs_le,geometry] using hq
    have hu := (hVertical D hq'.1 hq'.2.1 hq'.2.2).1
    simpa [Q',incidenceBox,mem_product,mem_Icc,← abs_le,geometry] using
      And.intro (hq'.1.trans hD₁') (And.intro (hq'.2.1.trans hD₁') hu)
  have hpoint (p : Ω) : (∑ e ∈ Q, a (O.eval (M.rowYX ((e.1,e.2.1),e.2.2)) p)) ≤
      C*((B*D : ℕ) : ℝ)^M.homogeneousDimension*Real.sqrt J*Real.log (2+J) := by
    let P := M.transferP (B*D) O.eval G p
    let S := M.transferS (B*D) O.eval F p
    have hrep (e : ℤ × ℤ × M.Vertical (R := ℤ)) (he : e ∈ Q) :
        a (O.eval (M.rowYX ((e.1,e.2.1),e.2.2)) p) = latticeSelectedMax M.geometry (B*D) L N K J f P S e := by
      have he' : |e.1| ≤ (D : ℤ) ∧ |e.2.1| ≤ (D : ℤ) ∧ e.2.2 ∈ M.integerVerticalBox D := by
        simpa [Q,incidenceBox,mem_product,mem_Icc,← abs_le,geometry] using he
      unfold a actionSelectedMax latticeSelectedMax
      congr 1
      funext n
      exact (M.transfer_edgeAverage hB hVertical D O F G p he'.1 he'.2.1 he'.2.2 f _
        (hsup n.val (Nat.le_of_lt_succ n.isLt))).symm
    rw [sum_congr rfl hrep]
    exact (sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => OrderedList.selectedMax_nonneg _)).trans
      (h (B*D) K J (hD.trans hD₁) (hD'.trans hD₁) hJ P S
        (M.transferP_inBox _ O.eval hG p) (M.transferS_inBox _ O.eval hF p))
  have hm (n : Fin (R+1)) : Measurable (fun p =>
      actionKernelAverage D U V F G (binIntegral (dilationDensity (meshTime L N n.val) f)) p) := by
    apply Finset.measurable_sum
    intro w _
    have hmU : Preserves μ (U^w) := (preservingSubgroup μ).zpow_mem hU w
    have hmV : Preserves μ (V^w) := (preservingSubgroup μ).zpow_mem hV w
    exact ((hFm.comp hmU.1.measurable).mul (hGm.comp hmV.1.measurable)).mul measurable_const
  have haMeas : Measurable a := OrderedList.measurable_selectedMax hm
  have hm0 : 0 ≤ ∫ v, |f v| := integral_nonneg fun _ => abs_nonneg _
  have ha0 (p : Ω) : 0 ≤ a p := OrderedList.selectedMax_nonneg _
  have haI : Integrable a μ := by
    refine (integrable_const (2*(J : ℝ)*(∫ v, |f v|))).mono' haMeas.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (ha0 p)]
      apply OrderedList.selectedMax_le hm0
      intro n
      have hn : 0 < meshTime L N n.val := (meshTime_start hL hN ▸ Nat.mul_pos hN hL').trans_le
        ((meshTime_strictMono hL hN).monotone (Nat.zero_le _))
      exact norm_actionKernelAverage_le D U V hF hG (by exact_mod_cast hn) hfi p
  have hcount := M.integrate_box_translate μ O.eval O.preserves haI hpoint
  have hmass := (mul_le_mul_of_nonneg_right (M.incidenceBox_card_lower hD) (integral_nonneg ha0)).trans hcount
  have hDp : 0 < (D : ℝ)^M.homogeneousDimension := by positivity
  apply (le_of_mul_le_mul_left _ hDp)
  simpa [Nat.cast_mul,mul_pow,mul_assoc,mul_left_comm,mul_comm] using hmass

end NilpotentActions.GradedModel
end

section
open MeasureTheory
namespace NilpotentActions

private theorem index_succ_le {J : ℕ} {f : Fin J → ℕ} (hf : StrictMono f)
    (hp : ∀ i, 0 < f i) (i : Fin J) : i.val + 1 ≤ f i := by
  cases J with
  | zero => exact Fin.elim0 i
  | succ J =>
    induction i using Fin.induction with
    | zero => exact hp _
    | succ i hi =>
      have hlt := hf i.castSucc_lt_succ
      change i.val + 1 ≤ f i.castSucc at hi
      change i.val + 1 + 1 ≤ f i.succ
      omega

/-- At most R-1 jumps can start before the positive integer R. -/
theorem Jumps.discard_early {a : ℕ → ℂ} {δ : ℝ} {J R : ℕ}
    (h : Jumps δ J a) (hR : 0 < R) :
    ∃ l r : Fin (J - (R-1)) → ℕ,
      (∀ i, R ≤ l i ∧ l i < r i ∧ δ < ‖a (r i) - a (l i)‖) ∧
      ∀ i j, i < j → r i ≤ l j := by
  obtain ⟨l, r, hw, ho⟩ := h
  have hs := jump_starts_strict (fun i => (hw i).2.1) ho
  let e (i : Fin (J-(R-1))) : Fin J := ⟨i.val + (R-1), by have := i.isLt; omega⟩
  refine ⟨l ∘ e, r ∘ e, fun i => ⟨?_, (hw (e i)).2⟩, fun i j hij => ho _ _ ?_⟩
  · have hbound := index_succ_le hs (fun j => (hw j).1) (e i)
    change R ≤ l (e i)
    change i.val + (R-1) + 1 ≤ l (e i) at hbound
    omega
  · change i.val + (R-1) < j.val + (R-1)
    exact Nat.add_lt_add_right hij _

theorem rate_le_of_le_double {J K : ℕ} (hK : 0 < K) (hKJ : K ≤ J) (hJK : J ≤ 2*K) :
    Rate K ≤ Real.sqrt 2 * Rate J := by
  have hj : (0 : ℝ) < J := by exact_mod_cast hK.trans_le hKJ
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have h₁ : Real.sqrt (J : ℝ) ≤ Real.sqrt 2 * Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hJK)
  have h₂ : Real.log (2 + (K : ℝ)) ≤ Real.log (2 + (J : ℝ)) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hlog : 0 ≤ Real.log (2 + (J : ℝ)) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) J])
  unfold Rate
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (Real.sqrt_pos.2 hk) (Real.sqrt_pos.2 hj)).2
  calc
    _ ≤ Real.log (2 + (J : ℝ)) * Real.sqrt (J : ℝ) :=
      mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _)
    _ ≤ _ := by
      have hl := mul_le_mul_of_nonneg_left h₁ hlog
      nlinarith only [hl]

def LateJumps (R : ℕ) (δ : ℝ) (J : ℕ) (a : ℕ → ℂ) : Prop :=
  ∃ l r : Fin J → ℕ, (∀ i, R ≤ l i ∧ l i < r i ∧ δ < ‖a (r i) - a (l i)‖) ∧
    ∀ i j, i < j → r i ≤ l j

theorem jumpBound_of_late {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a : Ω → ℕ → ℂ} {R : ℕ} (hR : 0 < R) {δ C : ℝ}
    (hC : 0 ≤ C) (h : ∀ J : ℕ, 0 < J → μ.real {x | LateJumps R δ J (a x)} ≤ C * Rate J) :
    JumpBound μ a (C * Real.sqrt 2 + Real.sqrt (2 * (R : ℝ)) / Real.log 3) δ := by
  intro J hJ
  have hJr : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hbase : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hnon : 0 ≤ Rate J := div_nonneg
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) J])) (Real.sqrt_nonneg _)
  by_cases hlarge : 2 * R ≤ J
  · let K := J - (R-1)
    have hK : 0 < K := by dsimp [K]; omega
    have hKJ : K ≤ J := Nat.sub_le _ _
    have hJK : J ≤ 2*K := by dsimp [K]; omega
    have hsub : {x | Jumps δ J (a x)} ⊆ {x | LateJumps R δ K (a x)} :=
      fun _ hx => hx.discard_early hR
    exact (measureReal_mono hsub).trans ((h K hK).trans (by
      have hh := mul_le_mul_of_nonneg_left (rate_le_of_le_double hK hKJ hJK) hC
      have hz := mul_nonneg (div_nonneg (Real.sqrt_nonneg (2 * (R : ℝ))) hbase.le) hnon
      nlinarith only [hh, hz]))
  · have h₁ : Real.log 3 ≤ Real.log (2 + (J : ℝ)) :=
      Real.log_le_log (by norm_num) (by
        have h₁ : (1 : ℝ) ≤ J := by exact_mod_cast hJ
        linarith)
    have h₂ : Real.sqrt (J : ℝ) ≤ Real.sqrt (2 * (R : ℝ)) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show J ≤ 2*R by omega))
    have hh : 1 ≤ (Real.sqrt (2 * (R : ℝ)) / Real.log 3) * Rate J := by
      unfold Rate
      rw [div_mul_div_comm]
      apply (le_div_iff₀ (mul_pos hbase (Real.sqrt_pos.2 hJr))).2
      simpa only [one_mul, mul_comm (Real.sqrt (2 * (R : ℝ)))] using
        mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (hbase.le.trans h₁)
    calc
      _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp
      _ ≤ _ := by
        rw [add_mul]
        exact hh.trans (le_add_of_nonneg_left (mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg 2)) hnon))

end NilpotentActions
end

section
open Finset
namespace NilpotentActions

/-- Comparing two discrete means by counting the shared prefix and the remaining tail. -/
theorem prefixAverage_sub_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    ‖(n : ℂ)⁻¹ * ∑ i ∈ range n, a i - (m : ℂ)⁻¹ * ∑ i ∈ range m, a i‖
      ≤ 2 * ((n : ℝ) - m) / n := by
  have hnc : (0 : ℝ) < n := by exact_mod_cast hm.trans_le hmn
  have hmc : (0 : ℝ) < m := by exact_mod_cast hm
  have hmc' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnc' : (n : ℂ) ≠ 0 := by exact_mod_cast (hm.trans_le hmn).ne'
  have hdiff : (0 : ℝ) ≤ (n : ℝ) - m := by exact sub_nonneg.mpr (by exact_mod_cast hmn)
  let p := ∑ i ∈ range m, a i
  let q := ∑ i ∈ range (n-m), a (m+i)
  have hsum : (∑ i ∈ range n, a i) = p + q := by
    conv_lhs => rw [← Nat.add_sub_of_le hmn]
    exact sum_range_add a m (n-m)
  have hp : ‖p‖ ≤ (m : ℝ) := by
    calc
      _ ≤ ∑ i ∈ range m, ‖a i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ range m, (1 : ℝ) := sum_le_sum fun i _ => ha i
      _ = _ := by simp
  have hq : ‖q‖ ≤ (n : ℝ) - m := by
    calc
      _ ≤ ∑ i ∈ range (n-m), ‖a (m+i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ range (n-m), (1 : ℝ) := sum_le_sum fun i _ => ha _
      _ = _ := by simp [Nat.cast_sub hmn]
  have halg : (n : ℂ)⁻¹ * (p+q) - (m : ℂ)⁻¹ * p =
      -(((n : ℂ) - m) / ((m : ℂ) * n)) * p + (n : ℂ)⁻¹ * q := by
    field_simp
    ring
  have hcast (k : ℕ) : ‖(k : ℂ)‖ = (k : ℝ) := Complex.norm_natCast k
  have hnum : ‖(n : ℂ) - m‖ = (n : ℝ) - m := by
    rw [← Nat.cast_sub hmn, hcast, Nat.cast_sub hmn]
  rw [hsum, halg]
  calc
    _ ≤ ‖-(((n : ℂ) - m) / ((m : ℂ) * n)) * p‖ + ‖(n : ℂ)⁻¹ * q‖ := norm_add_le _ _
    _ ≤ (((n : ℝ) - m) / ((m : ℝ) * n)) * m + (n : ℝ)⁻¹ * ((n : ℝ) - m) := by
      simp only [norm_mul, norm_neg, norm_div, norm_inv, hnum, hcast]
      gcongr
    _ = _ := by
      field_simp
      ring

theorem prefixAverage_sub_le_of_bound (a : ℕ → ℂ) {B : ℝ} (hB : 0 < B)
    (ha : ∀ i, ‖a i‖ ≤ B) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    ‖(n : ℂ)⁻¹ * ∑ i ∈ range n, a i - (m : ℂ)⁻¹ * ∑ i ∈ range m, a i‖
      ≤ B * (2 * ((n : ℝ)-m)/n) := by
  let b (i : ℕ) := a i / (B : ℂ)
  have hbc : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hb (i : ℕ) : ‖b i‖ ≤ 1 := by
    change ‖a i/(B : ℂ)‖ ≤ 1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hB.le, div_le_one hB]
    exact ha i
  have hs (k : ℕ) : (k : ℂ)⁻¹ * ∑ i ∈ range k, a i =
      (B : ℂ) * ((k : ℂ)⁻¹ * ∑ i ∈ range k, b i) := by
    have hsum : (∑ i ∈ range k, a i) = (B : ℂ) * ∑ i ∈ range k, b i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by
        change a i = (B : ℂ) * (a i / (B : ℂ))
        rw [← mul_div_assoc, mul_comm (B : ℂ), mul_div_cancel_right₀ _ hbc]
    rw [hsum]
    ring
  rw [hs n, hs m, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB.le]
  exact mul_le_mul_of_nonneg_left (prefixAverage_sub_le b hb hm hmn) hB.le

noncomputable def lastMeshIndex (time : ℕ → ℕ) (K R : ℕ) (h : time 0 ≤ R) : ℕ :=
  ((range (K+1)).filter fun j => time j ≤ R).max'
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ K), h⟩⟩

theorem lastMeshIndex_spec (time : ℕ → ℕ) {K R : ℕ} (h : time 0 ≤ R) :
    lastMeshIndex time K R h ≤ K ∧ time (lastMeshIndex time K R h) ≤ R := by
  have hm := mem_filter.mp (max'_mem
    ((range (K+1)).filter fun j => time j ≤ R)
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ K), h⟩⟩)
  exact ⟨Nat.le_of_lt_succ (mem_range.mp hm.1), hm.2⟩

theorem lastMeshIndex_mono (time : ℕ → ℕ) {K R R' : ℕ} (h : time 0 ≤ R)
    (hRR' : R ≤ R') :
    lastMeshIndex time K R h ≤ lastMeshIndex time K R' (h.trans hRR') := by
  have hm := lastMeshIndex_spec time (K := K) h
  exact le_max' ((range (K+1)).filter fun j => time j ≤ R') (lastMeshIndex time K R h)
    (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hm.1), hm.2.trans hRR'⟩)

theorem one_sub_mesh_ratio_le (time : ℕ → ℕ) {K R : ℕ} (h : time 0 ≤ R)
    (hR : R ≤ time K) (hpos : ∀ j, 0 < time j) {e : ℝ} (he : 0 ≤ e)
    (hratio : ∀ j < K, (time (j+1) : ℝ) / (time j : ℝ) ≤ 1+e) :
    ((R : ℝ) - (time (lastMeshIndex time K R h) : ℝ)) / (R : ℝ) ≤ e := by
  let j := lastMeshIndex time K R h
  obtain ⟨hj, hjR⟩ := lastMeshIndex_spec time (K := K) h
  change j ≤ K at hj
  change time j ≤ R at hjR
  change ((R : ℝ) - (time j : ℝ)) / (R : ℝ) ≤ e
  have hp : (0 : ℝ) < (time j : ℝ) := by exact_mod_cast hpos j
  have hRr : (0 : ℝ) < R := by exact_mod_cast (hpos j).trans_le hjR
  rcases lt_or_eq_of_le hj with hjK | hjK
  · have hnext : R < time (j+1) := by
      by_contra! hh
      have he' : j+1 ≤ j := le_max' ((range (K+1)).filter fun j => time j ≤ R) (j+1)
        (mem_filter.mpr ⟨mem_range.mpr (Nat.succ_lt_succ hjK), hh⟩)
      omega
    have hnear := (div_le_iff₀ hp).mp (hratio j hjK)
    have hn : (R : ℝ) < time (j+1) := by exact_mod_cast hnext
    have hc : (time j : ℝ) ≤ R := by exact_mod_cast hjR
    apply (div_le_iff₀ hRr).2
    have hmul := mul_le_mul_of_nonneg_left hc he
    nlinarith only [hnear, hn, hmul]
  · have heq : R = time j := le_antisymm (by simpa [hjK] using hR) hjR
    simp [heq, he]

theorem rounded_sample_error_le (time : ℕ → ℕ) {K R : ℕ} (h : time 0 ≤ R)
    (hR : R ≤ time K) (hpos : ∀ j, 0 < time j) {e η : ℝ} (he : 0 ≤ e)
    (hratio : ∀ j < K, (time (j+1) : ℝ) / (time j : ℝ) ≤ 1+e)
    (a sample : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (hsample : ∀ j ≤ K,
      ‖(time j : ℂ)⁻¹ * ∑ i ∈ range (time j), a i - sample j‖ ≤ η) :
    ‖(R : ℂ)⁻¹ * ∑ i ∈ range R, a i - sample (lastMeshIndex time K R h)‖ ≤ 2*e+η := by
  let j := lastMeshIndex time K R h
  have hs := lastMeshIndex_spec time (K := K) h
  have hprefix := prefixAverage_sub_le a ha (hpos j) hs.2
  have hround := one_sub_mesh_ratio_le time h hR hpos he hratio
  let A := (R : ℂ)⁻¹ * ∑ i ∈ range R, a i
  let B := (time j : ℂ)⁻¹ * ∑ i ∈ range (time j), a i
  change ‖A - sample j‖ ≤ 2*e+η
  calc
    _ ≤ ‖A-B‖ + ‖B-sample j‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add (hprefix.trans (by rw [mul_div_assoc]; gcongr)) (hsample j hs.1)

end NilpotentActions
end

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace NilpotentActions

private theorem measureReal_le_integral_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : Set Ω} (hE : MeasurableSet E) {f : Ω → ℝ} (hf : Integrable f μ)
    (hNonneg : ∀ᵐ x ∂μ, 0 ≤ f x) {c : ℝ} (hc : 0 < c)
    (h : ∀ᵐ x ∂μ, x ∈ E → c ≤ f x) : μ.real E ≤ (∫ x, f x ∂μ)/c := by
  have hInd : Integrable (E.indicator fun _ => c) μ := (integrable_const c).indicator hE
  have hle : (∫ x, E.indicator (fun _ => c) x ∂μ) ≤ ∫ x, f x ∂μ := by
    apply integral_mono_ae hInd hf
    filter_upwards [hNonneg, h] with x hx hx'
    by_cases hmem : x ∈ E
    · rw [indicator_of_mem hmem]
      exact hx' hmem
    · rw [indicator_of_notMem hmem]
      exact hx
  rw [integral_indicator hE, setIntegral_const, smul_eq_mul] at hle
  exact (le_div_iff₀ hc).2 hle

/-- A finite testing bound for a dominating statistic controls the corresponding jump event. -/
theorem finite_jump_measure_of_statistic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {a : Ω → ℕ → ℂ} (ha : ∀ n, Measurable (fun x => a x n))
    {R : Set ℕ} {J : ℕ} (hJ : 0 < J) {δ C : ℝ} (hδ : 0 < δ) {f : Ω → ℝ}
    (hf : Integrable f μ) (hNonneg : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hdom : ∀ᵐ x ∂μ, JumpsOn R δ J (a x) → (J : ℝ)*δ/2 ≤ f x)
    (hInt : (∫ x, f x ∂μ) ≤ C * Real.sqrt J * Real.log (2+(J : ℝ))) :
    μ.real {x | JumpsOn R δ J (a x)} ≤ (2*C/δ)*Rate J := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hc : 0 < (J : ℝ)*δ/2 := by positivity
  calc
    _ ≤ (∫ x, f x ∂μ)/((J : ℝ)*δ/2) :=
      measureReal_le_integral_div (measurableSet_jumpsOn ha) hf hNonneg hc hdom
    _ ≤ (C * Real.sqrt J * Real.log (2+(J : ℝ)))/((J : ℝ)*δ/2) :=
      div_le_div_of_nonneg_right hInt hc.le
    _ = _ := by
      have hs : Real.sqrt (J : ℝ) ≠ 0 := (Real.sqrt_pos.2 hJr).ne'
      have hnormalize (j s l : ℝ) (hjs : s^2 = j) (hs : s ≠ 0) :
          C*s*l/(j*δ/2) = (2*C/δ)*(l/s) := by
        subst j
        field_simp
      unfold Rate
      exact hnormalize _ _ _ (Real.sq_sqrt hJr.le) hs

/-- Exhaust finite upper endpoints while keeping the cutoff on the initial time. -/
theorem late_jump_measure_of_finite {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {a : Ω → ℕ → ℂ} {R J : ℕ} (hR : 0 < R) {δ B : ℝ}
    (h : ∀ N : ℕ, μ.real {x | JumpsOn (Icc R N) δ J (a x)} ≤ B) :
    μ.real {x | LateJumps R δ J (a x)} ≤ B := by
  let E (N : ℕ) := {x | JumpsOn (Icc R N) δ J (a x)}
  have hmono : Monotone (Icc R : ℕ → Set ℕ) := fun _ _ h => Icc_subset_Icc_right h
  have hE : Monotone E := by
    intro N M hNM x hx
    obtain ⟨l, r, hlr, ho⟩ := hx
    exact ⟨l, r, fun i => ⟨hmono hNM (hlr i).1, hmono hNM (hlr i).2.1, (hlr i).2.2⟩, ho⟩
  have hunion : (⋃ N : ℕ, Icc R N) = Ici R := by
    ext n
    simp only [mem_iUnion, mem_Icc, mem_Ici]
    exact ⟨fun ⟨_, h, _⟩ => h, fun hn => ⟨n, hn, le_rfl⟩⟩
  have heq : (⋃ N, E N) = {x | LateJumps R δ J (a x)} := by
    rw [show (⋃ N, E N) = {x | JumpsOn (⋃ N, Icc R N) δ J (a x)} from jumpEventsOn_iUnion hmono δ J, hunion]
    ext x
    change JumpsOn (Ici R) δ J (a x) ↔ LateJumps R δ J (a x)
    constructor
    · rintro ⟨l,r,hlr,ho⟩
      exact ⟨l,r, fun i => ⟨(hlr i).1, (hlr i).2.2.2⟩, ho⟩
    · rintro ⟨l,r,hlr,ho⟩
      exact ⟨l,r, fun i => ⟨(hlr i).1, (hlr i).1.trans (hlr i).2.1.le,
        hR.trans_le (hlr i).1, (hlr i).2⟩, ho⟩
  rw [← heq]
  apply le_of_tendsto
    ((ENNReal.continuousAt_toReal (measure_ne_top μ (⋃ N, E N))).tendsto.comp
      (tendsto_measure_iUnion_atTop (μ := μ) hE))
  exact Eventually.of_forall h

/-- Rounding both endpoints preserves enough of each jump to charge it to the selected variation. -/
theorem selectedMax_dominates_rounded_jumps {K J : ℕ} (hJ : 0 < J) (time : ℕ → ℕ)
    (a : ℕ → ℂ) (b : Fin (K+1) → ℂ) {delta : ℝ} (hd : 0 < delta)
    (hclose : ∀ n (hn : time 0 ≤ n), n ≤ time K →
      ‖a n-b ⟨lastMeshIndex time K n hn,Nat.lt_succ_of_le (lastMeshIndex_spec time hn).1⟩‖ ≤ delta/4)
    (hj : JumpsOn (Icc (time 0) (time K)) delta J a) :
    (J : ℝ)*delta/2 ≤ OrderedList.selectedMax (J := J) b := by
  obtain ⟨l,r,hlr,ho⟩ := hj
  let L (i : Fin J) : Fin (K+1) := ⟨lastMeshIndex time K (l i) (hlr i).1.1,
    Nat.lt_succ_of_le (lastMeshIndex_spec time (hlr i).1.1).1⟩
  let R (i : Fin J) : Fin (K+1) := ⟨lastMeshIndex time K (r i) (hlr i).2.1.1,
    Nat.lt_succ_of_le (lastMeshIndex_spec time (hlr i).2.1.1).1⟩
  have hcloseL (i : Fin J) : ‖a (l i)-b (L i)‖ ≤ delta/4 := hclose _ _ (hlr i).1.2
  have hcloseR (i : Fin J) : ‖a (r i)-b (R i)‖ ≤ delta/4 := hclose _ _ (hlr i).2.1.2
  have hstep (i : Fin J) : L i < R i ∧ delta/2 < ‖b (R i)-b (L i)‖ := by
    have he : a (r i)-a (l i) = (a (r i)-b (R i))+(b (R i)-b (L i))+(b (L i)-a (l i)) := by abel
    have hnorm : ‖a (r i)-a (l i)‖ ≤ delta/4+‖b (R i)-b (L i)‖+delta/4 := by
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add_left (hcloseR i) _)) (by simpa [norm_sub_rev] using hcloseL i))
    have hd' : delta/2 < ‖b (R i)-b (L i)‖ := by linarith [(hlr i).2.2.2.2]
    have hm : L i ≤ R i := lastMeshIndex_mono time (hlr i).1.1 (hlr i).2.2.2.1.le
    refine ⟨lt_of_le_of_ne hm (fun h => ?_),hd'⟩
    rw [h,sub_self,norm_zero] at hd'
    linarith
  have hordered : ∀ i j, i < j → R i ≤ L j := fun i j hij =>
    lastMeshIndex_mono time (hlr i).2.1.1 (ho i j hij)
  have h := OrderedList.selectedMax_gt_of_ordered_jumps hJ L R hstep hordered
  linarith

theorem finite_jump_measure_of_mesh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {a : Ω → ℕ → ℂ} (ha : ∀ n, Measurable (fun x => a x n))
    {K J : ℕ} (hJ : 0 < J) (time : ℕ → ℕ) {b : Ω → Fin (K+1) → ℂ}
    {delta C : ℝ} (hd : 0 < delta)
    (hclose : ∀ x n (hn : time 0 ≤ n), n ≤ time K →
      ‖a x n-b x ⟨lastMeshIndex time K n hn,Nat.lt_succ_of_le (lastMeshIndex_spec time hn).1⟩‖ ≤ delta/4)
    (hI : Integrable (fun x => OrderedList.selectedMax (J := J) (b x)) μ)
    (hInt : (∫ x, OrderedList.selectedMax (J := J) (b x) ∂μ) ≤ C * Real.sqrt J * Real.log (2+(J : ℝ))) :
    μ.real {x | JumpsOn (Icc (time 0) (time K)) delta J (a x)} ≤ (2*C/delta)*Rate J := by
  apply finite_jump_measure_of_statistic ha hJ hd hI
    (Eventually.of_forall fun x => OrderedList.selectedMax_nonneg (b x)) _ hInt
  exact Eventually.of_forall fun x => selectedMax_dominates_rounded_jumps hJ time (a x) (b x) hd (hclose x)

namespace GradedModel

variable {d : ℕ} (A : GradedModel d) [A.ProductLaws] [A.AxisLaws] {Ω : Type*}

theorem actionKernelAverage_sub_disc_le (U V : Equiv.Perm Ω) {F G : Ω → ℂ}
    (hF : ∀ x, ‖F x‖ ≤ 1) (hG : ∀ x, ‖G x‖ ≤ 1) (p : Ω)
    {D W r : ℕ} (hr : 0 < r) (hD : W*r ≤ D) {f : ℝ → ℝ} (hf : Integrable f volume) :
    ‖actionKernelAverage D U V F G (binIntegral (dilationDensity r f)) p - disc U V F G p (W*r)‖ ≤
      ∫ x, |f x-normalizedBox W x| := by
  classical
  let N := W*r
  let I : Finset ℤ := Finset.Icc (-(D : ℤ)) (D : ℤ)
  let K (w : ℤ) : ℝ := if 0 ≤ w ∧ w < (N : ℤ) then (N : ℝ)⁻¹ else 0
  let e : ℕ ↪ ℤ := ⟨Int.ofNat,Int.ofNat_injective⟩
  have he : (I.filter fun w => 0 ≤ w ∧ w < (N : ℤ)) = (Finset.range N).map e := by
    ext w
    simp only [I,Finset.mem_filter,Finset.mem_Icc,Finset.mem_map,Finset.mem_range]
    constructor
    · rintro ⟨_,hw,hw'⟩
      refine ⟨w.toNat,?_,Int.toNat_of_nonneg hw⟩
      omega
    · rintro ⟨n,hn,rfl⟩
      change (-(D : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ D) ∧ 0 ≤ (n : ℤ) ∧ (n : ℤ) < N
      omega
  have hnorm : actionKernelAverage D U V F G K p = disc U V F G p N := by
    unfold actionKernelAverage disc
    have hfilt : (∑ w ∈ I, F ((U^w) p)*G ((V^w) p)*(K w : ℂ)) =
        ∑ w ∈ I.filter (fun w => 0 ≤ w ∧ w < (N : ℤ)),
          F ((U^w) p)*G ((V^w) p)*(N : ℂ)⁻¹ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : 0 ≤ w ∧ w < (N : ℤ) <;> simp [K,hw]
    rw [hfilt,he,Finset.sum_map,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    change F ((U^(n : ℤ)) p)*G ((V^(n : ℤ)) p)*(N : ℂ)⁻¹ = _
    rw [zpow_natCast,zpow_natCast]
    ring
  rw [show W*r=N by rfl,← hnorm]
  simp only [actionKernelAverage,← Finset.sum_sub_distrib,← mul_sub,← Complex.ofReal_sub]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun w => |binIntegral (dilationDensity r f) w - K w|) fun w _ => ?_).trans ?_)
  · simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_of_le_one_left (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left (hG _) (norm_nonneg _)).trans (by simpa using hF ((U^w) p))
  · exact sum_abs_binIntegral_dilation_sub_box I hf (by exact_mod_cast hr) (by dsimp [N]; push_cast; ring)

theorem binIntegral_dilation_eq_zero_outside_radius {f : ℝ → ℝ} {r B : ℝ} (hr : 0 < r)
    (hf : ∀ x ∉ Set.Icc (0 : ℝ) B, f x = 0) {D : ℕ} (hD : r*B ≤ D) {w : ℤ}
    (hw : ¬ |w| ≤ (D : ℤ)) : binIntegral (dilationDensity r f) w = 0 := by
  apply binIntegral_eq_zero_outside (B := r*B)
  · intro x hx
    unfold dilationDensity
    rw [hf _ (fun h => hx ⟨by simpa using (le_div_iff₀ hr).mp h.1,
      by rw [mul_comm]; exact (div_le_iff₀ hr).mp h.2⟩),mul_zero]
  · by_cases hw₀ : w < 0
    · exact Or.inl hw₀
    · right
      have h : (D : ℤ) < w := lt_of_not_ge (by simpa [abs_of_nonneg (le_of_not_gt hw₀)] using hw)
      exact hD.trans_lt (by exact_mod_cast h)

set_option maxHeartbeats 800000 in
theorem lateJumps_of_testingAt {L : ℕ} (hL : 2 ≤ L) (hd : 2^d ∣ L) (h₂ : 2 ∣ L)
    (hTest : TestingAt A.geometry L) {delta : ℝ} (hdelta : 0 < delta) :
    ∃ (R : ℕ) (C : ℝ), 0 < R ∧ 0 < C ∧
      ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (U V : Equiv.Perm X), Preserves μ U → Preserves μ V → A.OrbitFamily μ U V →
      ∀ F G : X → ℂ, Measurable F → Measurable G → (∀ x, ‖F x‖ ≤ 1) → (∀ x, ‖G x‖ ≤ 1) →
      ∀ J : ℕ, 0 < J → μ.real {x | LateJumps R delta J (disc U V F G x)} ≤ C*Rate J := by
  let eta := delta/8
  have heta : 0 < eta := by positivity
  obtain ⟨W,B,f,U,hW,hf,hfi,_,hs,_,herr,hmom⟩ := exists_moment_kernel d heta
  obtain ⟨M,hM₀⟩ := exists_nat_gt (max 1 (16/delta))
  have hM' : (1 : ℝ) ≤ M := (le_max_left _ _).trans hM₀.le
  have hM : 0 < M := by exact_mod_cast zero_lt_one.trans_le hM'
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
  have hMrate : 2*(M : ℝ)⁻¹+eta ≤ delta/4 := by
    have hm : 16/delta ≤ (M : ℝ) := (le_max_right _ _).trans hM₀.le
    have hm' := (div_le_iff₀ hdelta).mp hm
    have hh : 2/(M : ℝ) ≤ delta/8 := (div_le_iff₀ hMreal).mpr (by nlinarith only [hm'])
    rw [← div_eq_mul_inv]
    dsimp [eta]
    linarith
  obtain ⟨C,hC,htest⟩ := A.actionMax hL hM hd h₂ hTest U hf hfi hs hmom
  let time (n : ℕ) := W*meshTime L M n
  have hposMesh (n : ℕ) : 0 < meshTime L M n := (meshTime_start hL hM ▸ Nat.mul_pos hM (by omega)).trans_le
    ((meshTime_strictMono hL hM).monotone (Nat.zero_le _))
  have hpos (n : ℕ) : 0 < time n := Nat.mul_pos hW (hposMesh n)
  refine ⟨time 0,2*C/delta,hpos 0,by positivity,?_⟩
  intro X _ μ _ U V hU hV O F G hFm hGm hF hG J hJ
  let a := disc U V F G
  have ha (n : ℕ) : Measurable (fun x => a x n) := by
    have hUF (i : ℕ) : Measurable (fun x => F ((U^i) x)) :=
      hFm.comp (show Preserves μ (U^i) from (preservingSubgroup μ).pow_mem hU i).1.measurable
    have hVG (i : ℕ) : Measurable (fun x => G ((V^i) x)) :=
      hGm.comp (show Preserves μ (V^i) from (preservingSubgroup μ).pow_mem hV i).1.measurable
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ => (hUF i).mul (hVG i))
  apply late_jump_measure_of_finite (hpos 0)
  intro Umax
  obtain ⟨k,hk⟩ := exists_nat_gt (Umax : ℝ)
  let K := k
  let N := (K+1)*meshLength L M
  have hterm : Umax ≤ time N := by
    have hK : Umax ≤ K := by exact_mod_cast hk.le
    have hP : K ≤ L^(K+2) := by
      have hh : K < 2^(K+2) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      exact hh.le.trans (Nat.pow_le_pow_left hL _)
    refine hK.trans (hP.trans ?_)
    dsimp only [time,N]
    rw [meshTime_terminal hL hM]
    exact (Nat.le_mul_of_pos_left _ hM).trans (Nat.le_mul_of_pos_left _ hW)
  obtain ⟨D,hD₀⟩ := exists_nat_gt (max 1 (max (scale L K 0 : ℝ)
    (max (time N : ℝ) ((meshTime L M N : ℝ)*max 0 B))))
  have hD : 1 ≤ D := by exact_mod_cast (le_max_left _ _).trans hD₀.le
  have hD' : scale L K 0 ≤ D := by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hD₀.le)
  have hDN : time N ≤ D := by
    exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hD₀.le))
  have hsup (n : ℕ) (hn : n ≤ N) (w : ℤ) (hw : ¬ |w| ≤ (D : ℤ)) :
      binIntegral (dilationDensity (meshTime L M n) f) w = 0 := by
    have hrn : 0 < (meshTime L M n : ℝ) := by exact_mod_cast hposMesh n
    have hr₁ : (meshTime L M n : ℝ) ≤ (meshTime L M N : ℝ) := by
      exact_mod_cast (meshTime_strictMono hL hM).monotone hn
    have hr₂ : (meshTime L M N : ℝ)*max 0 B ≤ D :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hD₀.le))
    exact binIntegral_dilation_eq_zero_outside_radius hrn hs
      ((mul_le_mul_of_nonneg_left (le_max_right 0 B) hrn.le).trans
        ((mul_le_mul_of_nonneg_right hr₁ (le_max_left 0 B)).trans hr₂)) hw
  let samples (x : X) (i : Fin (N+1)) :=
    actionKernelAverage D U V F G (binIntegral (dilationDensity (meshTime L M i.val) f)) x
  have hclose (x : X) (r : ℕ) (hr : time 0 ≤ r) (hr' : r ≤ time N) :
      ‖a x r-samples x ⟨lastMeshIndex time N r hr,Nat.lt_succ_of_le (lastMeshIndex_spec time hr).1⟩‖ ≤ delta/4 := by
    let g (i : ℕ) := F ((U^i) x)*G ((V^i) x)
    let sample (i : ℕ) := actionKernelAverage D U V F G (binIntegral (dilationDensity (meshTime L M i) f)) x
    refine (rounded_sample_error_le time hr hr' hpos (e := (M : ℝ)⁻¹) (η := eta)
      (inv_nonneg.mpr hMreal.le) ?_ g sample ?_ ?_).trans hMrate
    · intro i _
      have hW' : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
      dsimp only [time]
      push_cast
      have hratio := meshTime_succ_div_le hL hM i
      rw [one_div] at hratio
      convert hratio using 1
      field_simp [hW', show (meshTime L M i : ℝ) ≠ 0 by exact_mod_cast (hposMesh i).ne']
    · intro i
      dsimp [g]
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hG _) (norm_nonneg _)).trans (by simpa using hF ((U^i) x))
    · intro i hi
      have hj : W*meshTime L M i ≤ D := (Nat.mul_le_mul_left _ ((meshTime_strictMono hL hM).monotone hi)).trans hDN
      have hv := (actionKernelAverage_sub_disc_le U V hF hG x (hposMesh i) hj hfi).trans
        (by simpa only [Real.norm_eq_abs] using herr)
      rw [norm_sub_rev] at hv
      exact hv
  have ht := htest X μ U V hU hV O F G hFm hGm hF hG D K J hD hD' (Nat.succ_le_of_lt hJ) hsup
  have hI : Integrable (fun x => OrderedList.selectedMax (J := J) (samples x)) μ := by
    have hmeas (i : Fin (N+1)) : Measurable (fun x => samples x i) := by
      apply Finset.measurable_sum
      intro w _
      have hmU : Preserves μ (U^w) := (preservingSubgroup μ).zpow_mem hU w
      have hmV : Preserves μ (V^w) := (preservingSubgroup μ).zpow_mem hV w
      exact ((hFm.comp hmU.1.measurable).mul (hGm.comp hmV.1.measurable)).mul measurable_const
    have hm₀ : 0 ≤ ∫ x, |f x| := integral_nonneg fun _ => abs_nonneg _
    refine (integrable_const (2*(J : ℝ)*(∫ x, |f x|))).mono'
      (OrderedList.measurable_selectedMax hmeas).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (OrderedList.selectedMax_nonneg _)]
      exact OrderedList.selectedMax_le hm₀ fun i => norm_actionKernelAverage_le D U V hF hG (by exact_mod_cast hposMesh i.val) hfi x
  refine (measureReal_mono (fun x hx => ?_) (measure_ne_top μ _)).trans
    (finite_jump_measure_of_mesh ha hJ time hdelta hclose hI ht)
  obtain ⟨l,r,hlr,ho⟩ := hx
  exact ⟨l,r,fun i => ⟨⟨(hlr i).1.1,(hlr i).1.2.trans hterm⟩,
    ⟨(hlr i).2.1.1,(hlr i).2.1.2.trans hterm⟩,(hlr i).2.2⟩,ho⟩

end GradedModel

end NilpotentActions
end

noncomputable section
open Filter MeasureTheory Set
namespace NilpotentActions

universe u

/-- A bound for measurable unit inputs and jumps starting after a fixed cutoff. -/
def LateClassControl (d : ℕ) (δ : ℝ) : Prop :=
  ∃ (R : ℕ) (C : ℝ), 0 < R ∧ 0 ≤ C ∧
    ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (U V : Equiv.Perm X), Preserves μ U → Preserves μ V → ClassLE d {U,V} →
      ∀ F G : X → ℂ, Measurable F → Measurable G → (∀ x, ‖F x‖ ≤ 1) → (∀ x, ‖G x‖ ≤ 1) →
        ∀ J : ℕ, 0 < J → μ.real {x | LateJumps R δ J (disc U V F G x)} ≤ C*Rate J

theorem class_jumpBound_of_late_control {d : ℕ} {δ : ℝ} (h : LateClassControl.{u} d δ) :
    ∃ C > 0, ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (U V : Equiv.Perm X), Preserves μ U → Preserves μ V → ClassLE d {U,V} →
      ∀ F G : X → ℂ, UnitInput μ F → UnitInput μ G → JumpBound μ (disc U V F G) C δ := by
  obtain ⟨R, C, hR, hC, hBound⟩ := h
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hbase : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨C * Real.sqrt 2 + Real.sqrt (2 * (R : ℝ)) / Real.log 3, by positivity, ?_⟩
  intro X _ μ _ U V hU hV hd F G hF hG
  obtain ⟨f, hmf, hbf, heqF⟩ := hF.exists_measurable_rep
  obtain ⟨g, hmg, hbg, heqG⟩ := hG.exists_measurable_rep
  have h := jumpBound_of_late hR hC (hBound X μ U V hU hV hd f g hmf hmg hbf hbg)
  intro J hJ
  have heq : {x | Jumps δ J (disc U V F G x)} =ᵐ[μ] {x | Jumps δ J (disc U V f g x)} :=
    (disc_ae_eq hU.1 hV.1 heqF heqG).mono fun _ hx => Iff.of_eq (congrArg (Jumps δ J) hx)
  rw [measureReal_congr heq]
  exact h J hJ

theorem lateClassControl_two_le {d : ℕ} {δ : ℝ} (hδ : 2 ≤ δ) : LateClassControl.{u} d δ := by
  refine ⟨1, 0, Nat.zero_lt_one, le_rfl, ?_⟩
  intro Ω _ μ _ U V _ _ _ F G _ _ hF hG J hJ
  have he : {x | LateJumps 1 δ J (disc U V F G x)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro x hx
    obtain ⟨l,r,hp,_⟩ := hx
    let i : Fin J := ⟨0,hJ⟩
    have hl : 0 < l i := (hp i).1
    have hr : 0 < r i := hl.trans (hp i).2.1
    have h₁ := norm_disc_le_one U V hF hG x hl
    have h₂ := norm_disc_le_one U V hF hG x hr
    have h₃ := norm_sub_le (disc U V F G x (r i)) (disc U V F G x (l i))
    linarith [(hp i).2.2]
  simp [he]

namespace GradedModel

variable {d : ℕ} (A : GradedModel d) [A.ProductLaws] [A.AxisLaws]

/-- Each class-`d` pair admits measure-preserving orbit evaluations on the model lattice. -/
def RealizesOrbits : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) (U V : Equiv.Perm X),
    Preserves μ U → Preserves μ V → ClassLE d {U,V} → Nonempty (A.OrbitFamily μ U V)

theorem realizesOrbits_of_subgroup {H : Subgroup (A.Point ℤ)}
    (hx : A.xAxis (1 : ℤ) ∈ H) (hy : A.yAxis (1 : ℤ) ∈ H)
    (h : RealizesActions.{0,u} d (⟨_,hx⟩ : H) ⟨_,hy⟩) : A.RealizesOrbits.{u} := by
  intro X _ μ U V hU hV hd
  obtain ⟨ρ, hX, hY, hρ⟩ := h X μ U V hU hV hd
  have ex : A.xAxis (-1 : ℤ) = (A.xAxis (1 : ℤ))⁻¹ := by
    simpa [xAxisHom] using map_inv A.xAxisHom (Multiplicative.ofAdd (1 : ℤ))
  have ey : A.yAxis (-1 : ℤ) = (A.yAxis (1 : ℤ))⁻¹ := by
    simpa [yAxisHom] using map_inv A.yAxisHom (Multiplicative.ofAdd (1 : ℤ))
  have hxn : A.xAxis (-1 : ℤ) ∈ H := by rw [ex]; exact H.inv_mem hx
  have hyn : A.yAxis (-1 : ℤ) ∈ H := by rw [ey]; exact H.inv_mem hy
  have eX : (⟨_,hxn⟩ : H) = (⟨_,hx⟩ : H)⁻¹ := Subtype.ext ex
  have eY : (⟨_,hyn⟩ : H) = (⟨_,hy⟩ : H)⁻¹ := Subtype.ext ey
  have hO := OrbitFamily.ofSubgroup A μ ρ hρ hxn hyn
  rw [eX,eY,hX,hY] at hO
  exact ⟨hO⟩

theorem lateClassControl_of_testingAt (hA : A.RealizesOrbits.{u}) {L : ℕ}
    (hL : 2 ≤ L) (hd : 2^d ∣ L) (h₂ : 2 ∣ L) (hTest : TestingAt A.geometry L)
    {δ : ℝ} (hδ : 0 < δ) : LateClassControl.{u} d δ := by
  obtain ⟨R,C,hR,hC,hBound⟩ := A.lateJumps_of_testingAt hL hd h₂ hTest hδ
  refine ⟨R,C,hR,hC.le,?_⟩
  intro X _ μ _ U V hU hV hclass F G hFm hGm hF hG J hJ
  obtain ⟨O⟩ := hA X μ U V hU hV hclass
  exact hBound X μ U V hU hV O F G hFm hGm hF hG J hJ

theorem discreteAtClass (hA : A.RealizesOrbits.{u}) {L : ℕ}
    (hL : 2 ≤ L) (hd : 2^d ∣ L) (h₂ : 2 ∣ L) (hTest : TestingAt A.geometry L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (U V : Equiv.Perm X), Preserves μ U → Preserves μ V → ClassLE d {U,V} →
      ∀ F G : X → ℂ, UnitInput μ F → UnitInput μ G → JumpBound μ (disc U V F G) C δ :=
  class_jumpBound_of_late_control (A.lateClassControl_of_testingAt hA hL hd h₂ hTest hδ)

end GradedModel

end NilpotentActions
end

section
namespace NilpotentActions

/-- Uniform late control in each class at least two suffices for the discrete estimate. -/
theorem discreteJumps_of_lateClassControl
    (h : ∀ d ≥ 2, ∀ δ : ℝ, 0 < δ → δ < 2 → LateClassControl.{u} d δ) : DiscreteJumps.{u} := by
  intro d δ hδ
  let e := max d 2
  have he : 2 ≤ e := le_max_right _ _
  have hde : d ≤ e := le_max_left _ _
  have hLate : LateClassControl.{u} e δ := by
    by_cases hsmall : δ < 2
    · exact h e he δ hδ hsmall
    · exact lateClassControl_two_le (le_of_not_gt hsmall)
  obtain ⟨C, hC, hbound⟩ := class_jumpBound_of_late_control hLate
  refine ⟨C, hC, ?_⟩
  intro X _ μ _ U V hU hV hd F G hF hG
  exact hbound X μ U V hU hV (hd.mono (Set.Subset.rfl) hde) F G hF hG

theorem discreteJumps_of_testing
    (h : ∀ d ≥ 2, ∃ (A : GradedModel d) (hP : A.ProductLaws) (hX : A.AxisLaws),
      @GradedModel.RealizesOrbits.{u} d A hP ∧ Testing (@GradedModel.geometry d A hP)) :
    DiscreteJumps.{u} := by
  apply discreteJumps_of_lateClassControl
  intro d hd δ hδ _
  obtain ⟨A,hP,hX,hA,n₀,hn₀,hTest⟩ := h d hd
  letI := hP
  letI := hX
  let n := max 1 n₀
  have hn₁ : 1 ≤ n := le_max_left _ _
  have hn₀' : n₀ ≤ n := le_max_right _ _
  have hd' : d ≤ n := hn₀.trans hn₀'
  exact A.lateClassControl_of_testingAt hA (Nat.le_pow hn₁)
    (pow_dvd_pow _ hd') (by simpa using pow_dvd_pow (2 : ℕ) hn₁) (hTest n hn₀') hδ

end NilpotentActions
end

noncomputable section
namespace NilpotentActions.WordAlgebra

theorem xGenerator_mem {d : ℕ} (hd : 1 ≤ d) : xGenerator hd ∈ generatedAxisSubgroup hd :=
  Subgroup.subset_closure (by simp)

theorem yGenerator_mem {d : ℕ} (hd : 1 ≤ d) : yGenerator hd ∈ generatedAxisSubgroup hd :=
  Subgroup.subset_closure (by simp)

universe u

theorem integralLyndon_realizesActions {d : ℕ} (hd : 1 ≤ d) :
    RealizesActions.{0,u} d (⟨xGenerator hd,xGenerator_mem hd⟩ : generatedAxisSubgroup hd)
      ⟨yGenerator hd,yGenerator_mem hd⟩ :=
  realizesActions_of_freeClassEquiv (freeClassLyndonEquiv hd)
    (Subtype.ext (freeClassLyndonEquiv_x hd)) (Subtype.ext (freeClassLyndonEquiv_y hd))

theorem integralLyndon_realizesOrbits {d : ℕ} (hd : 1 ≤ d) : (integralLyndonModel hd).RealizesOrbits.{u} :=
  (integralLyndonModel hd).realizesOrbits_of_subgroup (xGenerator_mem hd) (yGenerator_mem hd)
    (integralLyndon_realizesActions hd)

/-- The integral model and both generating axes are chosen as a function only of the class bound. -/
theorem universalModel (d : ℕ) (hd : 1 ≤ d) :
    ∃ (A : GradedModel.{0} d) (hP : A.ProductLaws) (_ : A.AxisLaws),
      @GradedModel.BracketLaws d A hP ∧ @GradedModel.RealizesOrbits.{u} d A hP :=
  ⟨integralLyndonModel hd,inferInstance,inferInstance,inferInstance,integralLyndon_realizesOrbits hd⟩

theorem discreteJumps_of_integralLyndon_testing
    (h : ∀ (d : ℕ) (hd : 2 ≤ d), Testing (integralLyndonModel (show 1 ≤ d by omega)).geometry) :
    DiscreteJumps.{u} := by
  apply discreteJumps_of_testing
  intro d hd
  have hd' : 1 ≤ d := by omega
  exact ⟨integralLyndonModel hd',inferInstance,inferInstance,integralLyndon_realizesOrbits hd',h d hd⟩

end NilpotentActions.WordAlgebra
end

section
namespace NilpotentActions

theorem Jumps.map_of_close {ι κ : Type*} [LinearOrder ι] [Zero ι] [LinearOrder κ] [Zero κ]
    {a : ι → ℂ} {b : κ → ℂ} {δ η : ℝ} {J : ℕ} (h : Jumps δ J a)
    {f : ι → κ} (hmono : Monotone f) (hpos : ∀ i > 0, 0 < f i)
    (hclose : ∀ i > 0, ‖a i - b (f i)‖ ≤ η) (hδ : 0 ≤ δ - 2 * η) :
    Jumps (δ - 2 * η) J b := by
  obtain ⟨l, r, hlr, ho⟩ := h
  refine ⟨f ∘ l, f ∘ r, ?_, fun i j hij => hmono (ho i j hij)⟩
  intro i
  obtain ⟨hl, hlt, hnorm⟩ := hlr i
  have hr := hl.trans hlt
  have hdecomp : a (r i) - a (l i) =
      (a (r i) - b (f (r i))) + (b (f (r i)) - b (f (l i))) +
        (b (f (l i)) - a (l i)) := by abel
  have hbound : ‖a (r i) - a (l i)‖ ≤ η + ‖b (f (r i)) - b (f (l i))‖ + η := by
    rw [hdecomp]
    exact (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add_left (hclose _ hr) _))
        (by simpa only [norm_sub_rev] using hclose _ hl))
  have hh : δ - 2 * η < ‖b (f (r i)) - b (f (l i))‖ := by linarith
  refine ⟨hpos _ hl, lt_of_le_of_ne (hmono hlt.le) ?_, hh⟩
  intro hf
  change f (l i) = f (r i) at hf
  rw [hf, sub_self, norm_zero] at hh
  exact (not_lt_of_ge hδ) hh

end NilpotentActions
end
