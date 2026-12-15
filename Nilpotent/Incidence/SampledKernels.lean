module

public import Nilpotent.Fitting.StoppedGains
public import Nilpotent.Incidence.FourierBlocks

/-!
# Sampled kernels
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical ENNReal InnerProductSpace
namespace NilpotentActions

def windowSlots (t : ℕ) := Ico (0 : ℤ) (t : ℤ)

@[simp] theorem windowSlots_card (t : ℕ) : (windowSlots t).card = t := by
  simp [windowSlots, Int.card_Ico]

@[simp] theorem windowSlots_fintype (t : ℕ) : Fintype.card (windowSlots t) = t := by
  simp

section Lift

variable {R G : Type*} (t : ℕ) (e : ℤ × R ≃ G) (W : Finset R)

def windowZeroExtend (f : EuclideanSpace ℂ W) (r : R) :=
  if h : r ∈ W then f ⟨r,h⟩ else 0

def windowEmbed : (↥(windowSlots t) × ↥W) ↪ G where
  toFun p := e (p.1.val,p.2.val)
  inj' := by
    intro p q h
    have h' := e.injective h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (Subtype.ext (congrArg Prod.snd h'))

def liftRowFn (f : EuclideanSpace ℂ W) (z : G) :=
  if (e.symm z).1 ∈ windowSlots t then windowZeroExtend W f (e.symm z).2 else 0

theorem liftRowFn_support (f : EuclideanSpace ℂ W) (z : G)
    (hz : z ∉ univ.map (windowEmbed t e W)) : liftRowFn t e W f z = 0 := by
  unfold liftRowFn windowZeroExtend
  split_ifs with h k
  · exact (hz (mem_map.mpr ⟨(⟨_,h⟩,⟨_,k⟩),mem_univ _,e.apply_symm_apply z⟩)).elim
  all_goals rfl

def windowLift : EuclideanSpace ℂ W →L[ℂ] lp (fun _ : G => ℂ) 2 := by
  have hmem (f : EuclideanSpace ℂ W) : Memℓp (liftRowFn t e W f) 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    exact summable_of_ne_finset_zero (s := univ.map (windowEmbed t e W)) fun z hz => by
      simp [liftRowFn_support t e W f z hz]
  let L : EuclideanSpace ℂ W →ₗ[ℂ] lp (fun _ : G => ℂ) 2 := {
    toFun f := ⟨liftRowFn t e W f,hmem f⟩
    map_add' f g := by
      ext z
      change liftRowFn t e W (f+g) z = liftRowFn t e W f z + liftRowFn t e W g z
      unfold liftRowFn windowZeroExtend
      split_ifs <;> simp
    map_smul' c f := by
      ext z
      change liftRowFn t e W (c • f) z = c • liftRowFn t e W f z
      unfold liftRowFn windowZeroExtend
      split_ifs <;> simp
  }
  exact L.toContinuousLinearMap

theorem windowLift_apply (f : EuclideanSpace ℂ W) (x : ℤ) (r : R) :
    windowLift t e W f (e (x,r)) =
      if x ∈ windowSlots t then windowZeroExtend W f r else 0 := by
  change liftRowFn t e W f (e (x,r)) = _
  simp only [liftRowFn,e.symm_apply_apply]

theorem windowLift_embed (f : EuclideanSpace ℂ W) (p : ↥(windowSlots t) × ↥W) :
    windowLift t e W f (windowEmbed t e W p) = f p.2 := by
  change windowLift t e W f (e (p.1.val,p.2.val)) = _
  simp [windowLift_apply,p.1.property,windowZeroExtend,p.2.property]

theorem windowLift_support (f : EuclideanSpace ℂ W) (z : G)
    (hz : z ∉ univ.map (windowEmbed t e W)) : windowLift t e W f z = 0 :=
  liftRowFn_support t e W f z hz

theorem windowLift_energy (f : EuclideanSpace ℂ W) :
    ‖windowLift t e W f‖^2 = (t : ℝ)*‖f‖^2 := by
  have he : ‖windowLift t e W f‖^2 = ∑' z, ‖windowLift t e W f z‖^2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (windowLift t e W f)
  rw [he,tsum_eq_sum (s := univ.map (windowEmbed t e W))]
  · rw [sum_map,Fintype.sum_prod_type,EuclideanSpace.norm_sq_eq]
    simp only [windowLift_embed,sum_const,card_univ,windowSlots_fintype,nsmul_eq_mul]
  · intro z hz
    simp [windowLift_support t e W f z hz]

/-- For row mass c, the corresponding lattice mass is c/t. -/
theorem windowLift_isometry (ht : 0 < t) (c : ℝ) (f : EuclideanSpace ℂ W) :
    c/(t : ℝ)*‖windowLift t e W f‖^2 = c*‖f‖^2 := by
  rw [windowLift_energy,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

theorem windowLift_adjoint (F : lp (fun _ : G => ℂ) 2) (r : W) :
    (windowLift t e W).adjoint F r = ∑ x : windowSlots t, F (e (x.val,r.val)) := by
  let f := EuclideanSpace.single r (1 : ℂ)
  have h (g : EuclideanSpace ℂ W) : ⟪f,g⟫_ℂ = g r := by
    simp [f,PiLp.inner_apply]
  rw [← h,ContinuousLinearMap.adjoint_inner_right,lp.inner_eq_tsum,
    tsum_eq_sum (s := univ.map (windowEmbed t e W))]
  · rw [sum_map,Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [windowLift_embed,RCLike.inner_apply']
    simp [f]
    rfl
  · intro z hz
    rw [windowLift_support t e W f z hz,inner_zero_left]

theorem windowLift_norm : ‖windowLift t e W‖ ≤ Real.sqrt t := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [windowLift_energy,mul_pow,Real.sq_sqrt (by positivity)]

variable (e' : ℤ × R ≃ G) (V : Finset R)

/-- In counting coordinates the adjoint with mass c/t on G and c on W and V
is t⁻¹ times the ordinary Hilbert space adjoint. -/
def windowCompression (T : lp (fun _ : G => ℂ) 2 →L[ℂ] lp (fun _ : G => ℂ) 2) :
    EuclideanSpace ℂ W →L[ℂ] EuclideanSpace ℂ V :=
  (t : ℂ)⁻¹ • ((windowLift t e' V).adjoint.comp (T.comp (windowLift t e W)))

theorem windowCompression_apply (T : lp (fun _ : G => ℂ) 2 →L[ℂ] lp (fun _ : G => ℂ) 2)
    (f : EuclideanSpace ℂ W) (r : V) :
    windowCompression t e W e' V T f r =
      (t : ℂ)⁻¹ * ∑ x : windowSlots t, T (windowLift t e W f) (e' (x.val,r.val)) := by
  change (t : ℂ)⁻¹ * (windowLift t e' V).adjoint (T (windowLift t e W f)) r = _
  rw [windowLift_adjoint]

theorem windowCompression_norm (ht : 0 < t)
    (T : lp (fun _ : G => ℂ) 2 →L[ℂ] lp (fun _ : G => ℂ) 2) :
    ‖windowCompression t e W e' V T‖ ≤ ‖T‖ := by
  rw [windowCompression,norm_smul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (t : ℝ)⁻¹ * (‖(windowLift t e' V).adjoint‖ * ‖T.comp (windowLift t e W)‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
    _ ≤ (t : ℝ)⁻¹ * (Real.sqrt t * (‖T‖ * Real.sqrt t)) := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      have h := (ContinuousLinearMap.opNorm_comp_le T (windowLift t e W)).trans
        (mul_le_mul_of_nonneg_left (windowLift_norm t e W) (norm_nonneg T))
      gcongr
      exact windowLift_norm t e' V
    _ = ‖T‖ := by
      rw [mul_left_comm (Real.sqrt _),Real.mul_self_sqrt (by positivity),mul_comm ‖T‖,
        inv_mul_cancel_left₀ (by positivity)]

end Lift

section Kernel

variable {X Y : Type*} [Fintype X] [Fintype Y] (K : X → Y → ℂ)

def windowKernel : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X :=
  LinearMap.toContinuousLinearMap {
    toFun f := WithLp.toLp 2 (fun x => ∑ y, K x y * f y)
    map_add' f g := by ext x; simp [mul_add,sum_add_distrib]
    map_smul' c f := by ext x; simp [mul_left_comm c, mul_sum]
  }

theorem windowKernel_apply (f : EuclideanSpace ℂ Y) (x : X) :
    windowKernel K f x = ∑ y, K x y * f y := rfl

theorem windowKernel_adjoint :
    (windowKernel K).adjoint = windowKernel (fun y x => star (K x y)) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro f g
  rw [PiLp.inner_apply,PiLp.inner_apply]
  simp only [windowKernel_apply,RCLike.inner_apply',starRingEnd_apply,star_sum,
    star_mul,star_star,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

end Kernel

section Graph

variable {U : Type*} (t : ℕ) (W V : Finset (ℤ × U))

def InWindow : Prop := ∀ r ∈ W, r.1 ∈ windowSlots t

theorem windowZeroExtend_sum (hW : InWindow t W) (B : ℤ → U) (f : EuclideanSpace ℂ W) :
    (∑ x ∈ windowSlots t, windowZeroExtend W f (x,B x)) =
      ∑ r : W, if B r.val.1 = r.val.2 then f r else 0 := by
  let S := (windowSlots t).filter (fun x => (x,B x) ∈ W)
  calc
    _ = ∑ x ∈ S, windowZeroExtend W f (x,B x) := by
      refine (sum_subset (filter_subset _ _) fun x hx h => ?_).symm
      have hn : (x,B x) ∉ W := fun k => h (mem_filter.mpr ⟨hx,k⟩)
      exact dite_eq_right hn
    _ = _ := by
      rw [← sum_filter]
      refine sum_bij (fun x hx => ⟨(x,B x),(mem_filter.mp hx).2⟩)
        (fun x hx => mem_filter.mpr ⟨mem_univ _,rfl⟩) ?_ ?_ ?_
      · intro x hx y hy he
        exact congrArg (fun r : W => r.val.1) he
      · rintro ⟨⟨x,u⟩,h⟩ hr
        have he : B x = u := (mem_filter.mp hr).2
        subst u
        exact ⟨x,mem_filter.mpr ⟨hW _ h,h⟩,rfl⟩
      · intro x hx
        exact dite_eq_left (mem_filter.mp hx).2

variable (κ : ℤ × ℤ → Equiv.Perm U)

def windowGraph :=
  windowKernel (fun (r : W) (s : V) =>
    if κ (r.val.1,s.val.1) r.val.2 = s.val.2 then (t : ℂ)⁻¹ else 0)

theorem windowGraph_apply (hV : InWindow t V) (f : EuclideanSpace ℂ V) (r : W) :
    windowGraph t W V κ f r = (t : ℂ)⁻¹ *
      ∑ y ∈ windowSlots t, windowZeroExtend V f (y,κ (r.val.1,y) r.val.2) := by
  rw [windowGraph,windowKernel_apply,windowZeroExtend_sum t V hV
    (fun y => κ (r.val.1,y) r.val.2),mul_sum]
  exact sum_congr rfl fun s _ => by split_ifs <;> simp

theorem windowGraph_adjoint_apply (hW : InWindow t W) (f : EuclideanSpace ℂ W) (s : V) :
    (windowGraph t W V κ).adjoint f s = (t : ℂ)⁻¹ *
      ∑ x ∈ windowSlots t, windowZeroExtend W f (x,(κ (x,s.val.1)).symm s.val.2) := by
  rw [windowGraph,windowKernel_adjoint,windowKernel_apply,windowZeroExtend_sum t W hW
    (fun x => (κ (x,s.val.1)).symm s.val.2),mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Equiv.symm_apply_eq,eq_comm (a := s.val.2)]
  split_ifs <;> simp

end Graph

private theorem windowCutoff {ψ : ℝ → ℝ} (hψ : ∀ x, |x| ≤ 1 → ψ x = 1)
    {B : ℝ} (hB : 1 ≤ B) {t : ℕ} (ht : 0 < t) {x : ℤ} (hx : x ∈ windowSlots t)
    (F : ℤ → ℂ) (hF : ∀ u ∉ windowSlots t, F u = 0) :
    (∑ a ∈ Icc (-⌊B*t⌋) ⌊B*t⌋, (ψ ((a : ℝ)/t) : ℂ) * F (a+x)) =
      ∑ u ∈ windowSlots t, F u := by
  let e := Equiv.subRight x
  have ha (u : ℤ) (hu : u ∈ windowSlots t) : |u-x| ≤ (t : ℤ) := by
    simp only [windowSlots,mem_Ico] at hu hx
    rw [abs_le]
    omega
  have hs : (windowSlots t).map e.toEmbedding ⊆ Icc (-⌊B*t⌋) ⌊B*t⌋ := by
    intro a h
    obtain ⟨u,hu,rfl⟩ := mem_map.mp h
    exact mem_Icc.mpr (abs_le.mp ((ha u hu).trans (Int.le_floor.mpr (by
      rw [Int.cast_natCast]
      exact le_mul_of_one_le_left (by positivity) hB))))
  rw [← sum_subset hs]
  · rw [sum_map]
    refine sum_congr rfl fun u hu => ?_
    change (ψ (((u-x : ℤ) : ℝ)/t) : ℂ)*F (u-x+x) = _
    have hd : |(((u-x : ℤ) : ℝ)/t)| ≤ 1 := by
      rw [abs_div,abs_of_nonneg (by positivity : (0 : ℝ) ≤ t),
        div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast ha u hu
    rw [hψ _ hd,Complex.ofReal_one,one_mul,sub_add_cancel]
  · intro a _ h
    rw [hF (a+x) (fun ha => h (mem_map.mpr ⟨a+x,ha,add_sub_cancel_right _ _⟩)),mul_zero]

namespace GradedModel

def windowScalar (ψ : ℝ → ℝ) (B : ℝ) (t : ℕ) : ℂ :=
  ((sampledHorizontalMass ψ B t : ℂ)/(t : ℂ))^2

theorem windowScalar_bound (ψ : ℝ → ℝ) (hψ : Continuous ψ) {B : ℝ} (hB : 1 ≤ B) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ t : ℕ, 0 < t → ‖windowScalar ψ B t‖ ≤ P := by
  obtain ⟨U,hU⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hψ.continuousOn
  have hu : 0 ≤ U := (norm_nonneg (ψ 0)).trans (hU 0 ⟨by linarith,by linarith⟩)
  refine ⟨((2*B+1)*U)^2,sq_nonneg _,?_⟩
  intro t ht
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  let S := Icc (-⌊B*t⌋) ⌊B*t⌋
  have hb : 0 ≤ ⌊B*t⌋ := Int.floor_nonneg.mpr (mul_nonneg (by linarith) (by positivity))
  have hcard : (S.card : ℝ) ≤ (2*B+1)*t := by
    have h : (S.card : ℤ) = ⌊B*t⌋+1- -⌊B*t⌋ :=
      Int.card_Icc_of_le _ _ (by omega)
    have h' : (S.card : ℝ) = (⌊B*t⌋ : ℝ)+1- -(⌊B*t⌋ : ℝ) := by exact_mod_cast h
    rw [h']
    linarith [Int.floor_le (B*t)]
  have hm : ‖sampledHorizontalMass ψ B t‖ ≤ (2*B+1)*U*t := by
    calc
      _ ≤ ∑ _a ∈ S, U := by
        apply (norm_sum_le _ _).trans
        refine sum_le_sum fun a ha => hU _ (abs_le.mp ?_)
        rw [abs_div,abs_of_nonneg (by positivity : (0 : ℝ) ≤ t),
          div_le_iff₀ (by positivity)]
        have hk : |a| ≤ ⌊B*t⌋ := abs_le.mpr (mem_Icc.mp ha)
        exact (show |(a : ℝ)| ≤ (⌊B*t⌋ : ℝ) by exact_mod_cast hk).trans (Int.floor_le _)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_right_comm (2*B+1) U]
        exact mul_le_mul_of_nonneg_right hcard hu
  rw [windowScalar,norm_pow,norm_div,Complex.norm_real,Complex.norm_natCast]
  exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr hm) _

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def integralRowChart (first : Bool) : ℤ × M.IncidenceRow ≃ M.Point ℤ :=
  let e := (Equiv.prodAssoc _ _ _).symm
  if first then e.trans ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans M.rowYX)
  else e.trans M.rowXY

def windowIncidence (t : ℕ) (W V : Finset M.IncidenceRow) :=
  windowGraph t W V M.verticalShift

variable [M.AxisLaws]

theorem integralRowChart_step (a b x y : ℤ) (v : M.Vertical (R := ℤ)) :
    M.horizontalPoint a b * M.integralRowChart false (x,y,v) =
      M.integralRowChart true (b+y,a+x,(M.verticalShift (a+x,y)).symm v) := by
  change M.yAxis b * M.xAxis a * (M.xAxis x * M.yAxis y * v.val) =
    M.yAxis (b+y) * M.xAxis (a+x) * ((M.rowSwitchFactor (a+x,y))⁻¹ * v).val
  rw [Subgroup.coe_mul,Subgroup.coe_inv,M.rowSwitchFactor_val]
  change _ = M.yAxis (b+y) * M.xAxis (a+x) *
    (((M.xAxis (a+x) * M.yAxis y)⁻¹ * (M.yAxis y * M.xAxis (a+x)))⁻¹ * v.val)
  rw [M.xAxis_add,M.yAxis_add]
  group

variable {ψ : ℝ → ℝ} {B : ℝ} {t : ℕ} {W V : Finset M.IncidenceRow}

omit [M.AxisLaws] in
theorem windowScalar_apply (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1) (hB : 1 ≤ B)
    (T : M.LatticeL2 →L[ℂ] M.LatticeL2)
    (hT : ∀ f z, T f z = M.sampledHorizontalAverage ψ B t f z)
    (f : M.LatticeL2) (z : M.Point ℤ) :
    (windowScalar ψ B t • T) f z =
      (∑ a ∈ Icc (-⌊B*t⌋) ⌊B*t⌋, ∑ b ∈ Icc (-⌊B*t⌋) ⌊B*t⌋,
        (ψ ((a : ℝ)/t) : ℂ) * ψ ((b : ℝ)/t) * f (M.horizontalPoint a b*z))/(t : ℂ)^2 := by
  have h : (sampledHorizontalMass ψ B t : ℂ) ≠ 0 := by
    exact_mod_cast (sampledHorizontalMass_pos ψ (zero_le_one.trans hB)
      (by positivity : (0 : ℝ) ≤ t) hψ h0).ne'
  change windowScalar ψ B t * T f z = _
  rw [hT,windowScalar,sampledHorizontalAverage,div_pow,div_mul_div_comm,
    mul_comm ((t : ℂ)^2),mul_div_mul_left _ _ (pow_ne_zero 2 h)]

set_option maxHeartbeats 900000 in
theorem sample_lift (hψ : ∀ x, 0 ≤ ψ x) (h1 : ∀ x, |x| ≤ 1 → ψ x = 1)
    (hB : 1 ≤ B) (ht : 0 < t) (hW : InWindow t W) (hV : InWindow t V)
    (T : M.LatticeL2 →L[ℂ] M.LatticeL2)
    (hT : ∀ f z, T f z = M.sampledHorizontalAverage ψ B t f z)
    (f : EuclideanSpace ℂ W) (x : windowSlots t) (s : V) :
    (windowScalar ψ B t • T) (windowLift t (M.integralRowChart true) W f)
        (M.integralRowChart false (x.val,s.val)) = (M.windowIncidence t W V).adjoint f s := by
  let F (u : ℤ) := windowZeroExtend W f (u,(M.verticalShift (u,s.val.1)).symm s.val.2)
  have hF (u : ℤ) (hu : u ∉ windowSlots t) : F u = 0 :=
    dite_eq_right (fun h => hu (hW _ h))
  let L := windowLift t (M.integralRowChart true) W f
  let S := Icc (-⌊B*t⌋) ⌊B*t⌋
  have hy : s.val.1 ∈ windowSlots t := hV _ s.property
  have hb (a : ℤ) :
      (∑ b ∈ S, (ψ ((a : ℝ)/t) : ℂ)*ψ ((b : ℝ)/t)*
        L (M.horizontalPoint a b*M.integralRowChart false (x.val,s.val))) =
      (ψ ((a : ℝ)/t) : ℂ)*((t : ℂ)*F (a+x.val)) := by
    let G (u : ℤ) := if u ∈ windowSlots t then F (a+x.val) else 0
    have hG (u) (hu : u ∉ windowSlots t) : G u = 0 := ite_eq_right hu
    have hh : (∑ u ∈ windowSlots t, G u) = (t : ℂ)*F (a+x.val) := by
      rw [sum_congr rfl (g := fun _ => F (a+x.val)) (fun u hu => ite_eq_left hu),
        sum_const,windowSlots_card,nsmul_eq_mul]
    simp only [mul_assoc,← mul_sum]
    rw [← hh,← windowCutoff h1 hB ht hy G hG]
    apply congrArg (_ * ·)
    refine sum_congr rfl fun b _ => congrArg (_ * ·) ?_
    change windowLift t (M.integralRowChart true) W f
      (M.horizontalPoint a b*M.integralRowChart false (x.val,s.val.1,s.val.2)) = _
    rw [M.integralRowChart_step,windowLift_apply]
  rw [M.windowScalar_apply hψ (h1 0 (by simp)) hB T hT,windowIncidence,
    windowGraph_adjoint_apply _ _ _ _ hW]
  change (∑ a ∈ S, ∑ b ∈ S, (ψ ((a : ℝ)/t) : ℂ)*ψ ((b : ℝ)/t)*
    L (M.horizontalPoint a b*M.integralRowChart false (x.val,s.val)))/(t : ℂ)^2 =
      (t : ℂ)⁻¹ * ∑ u ∈ windowSlots t, F u
  simp only [hb,mul_left_comm _ (t : ℂ),← mul_sum]
  rw [windowCutoff h1 hB ht x.property F hF]
  field_simp

/-- The windows may be any finite subsets
of the indicated slots, including windows cut out in shifted coordinates. -/
theorem sample_compression (hψ : ∀ x, 0 ≤ ψ x) (h1 : ∀ x, |x| ≤ 1 → ψ x = 1)
    (hB : 1 ≤ B) (ht : 0 < t) (hW : InWindow t W) (hV : InWindow t V)
    (T : M.LatticeL2 →L[ℂ] M.LatticeL2)
    (hT : ∀ f z, T f z = M.sampledHorizontalAverage ψ B t f z) :
    (M.windowIncidence t W V).adjoint = windowCompression t (M.integralRowChart true) W
      (M.integralRowChart false) V (windowScalar ψ B t • T) := by
  ext f s
  rw [windowCompression_apply]
  simp only [M.sample_lift hψ h1 hB ht hW hV T hT,sum_const,card_univ,
    windowSlots_fintype,nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (by exact_mod_cast ht.ne' : (t : ℂ) ≠ 0)]

theorem sample_compression_count [M.BracketLaws]
    (hψ : ∀ x, 0 ≤ ψ x) (h1 : ∀ x, |x| ≤ 1 → ψ x = 1)
    (hB : 1 ≤ B) (ht : 0 < t) (hW : InWindow t W) (hV : InWindow t V) :
    (M.windowIncidence t W V).adjoint = windowCompression t (M.integralRowChart true) W
      (M.integralRowChart false) V (windowScalar ψ B t • M.countSampleOperator
        (M.horizontalStepKernel ψ B t) (M.horizontalStepKernel_l1 ψ (zero_le_one.trans hB)
          (Nat.cast_nonneg t) hψ (h1 0 (by simp)))) :=
  M.sample_compression hψ h1 hB ht hW hV _ (M.horizontalStepKernel_apply ψ
    (zero_le_one.trans hB) (Nat.cast_nonneg t) hψ (h1 0 (by simp)))

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical NNReal ContDiff
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

abbrev WindowRealRow := ℝ × (M.Index → ℝ)
abbrev WindowArgs := (ℝ × ℝ) × M.WindowRealRow × M.WindowRealRow

def shiftedWindowRow (t : ℕ) (σ : M.Point ℝ) (r : M.IncidenceRow) : M.WindowRealRow :=
  ((r.1 : ℝ)/t,(M.dilate (t : ℝ)⁻¹ (M.latticeReal r.2.val * σ⁻¹)).coord)

def windowDifference (x y' : ℤ) (r s : M.IncidenceRow) : M.Point ℤ :=
  M.integralRowChart true (y',r) * (M.integralRowChart false (x,s))⁻¹

/-- The first pair contains the two omitted variables x/t and y'/t.
The remaining pairs are the normalized first and second rows. -/
def windowArgument (p : M.WindowArgs) : M.Index → ℝ :=
  let g' := M.yAxis p.1.2 * M.xAxis p.2.1.1 * (⟨p.2.1.2⟩ : M.Point ℝ)
  let g := M.xAxis p.1.1 * M.yAxis p.2.2.1 * (⟨p.2.2.2⟩ : M.Point ℝ)
  (g' * g⁻¹).coord

private theorem scaledAxis (t : ℕ) (i : M.Index) (hi : M.weight i = 1) (x : ℤ) :
    M.scaledRealPoint t (M.coordinateAxis i x) = M.coordinateAxis i ((x : ℝ)/t) := by
  change M.dilate (t : ℝ)⁻¹ (M.coeffMap (Int.castRingHom ℝ) (M.coordinateAxis i x)) = _
  rw [M.coeffMap_coordinateAxis,M.dilate_coordinateAxis _ _ _ hi,div_eq_inv_mul]
  rfl

theorem windowArgument_shift (t : ℕ) (σ : M.Point ℝ) (x y' : ℤ) (r s : M.IncidenceRow) :
    meshNode (M.profileSpacing t) 0 (M.windowDifference x y' r s).coord =
      M.windowArgument (((x : ℝ)/t,(y' : ℝ)/t),M.shiftedWindowRow t σ r,M.shiftedWindowRow t σ s) := by
  rw [← M.scaledRealPoint_coord]
  change (M.scaledRealPoint t ((M.yAxis y' * M.xAxis r.1 * r.2.val) *
    (M.xAxis x * M.yAxis s.1 * s.2.val)⁻¹)).coord = _
  simp only [map_mul,map_inv,xAxis,yAxis,M.scaledAxis _ _ M.xWeight,M.scaledAxis _ _ M.yWeight]
  let b := M.dilationHom (t : ℝ)⁻¹ σ
  have h (v : M.Point ℤ) :
      M.dilate (t : ℝ)⁻¹ (M.latticeReal v * σ⁻¹) = M.scaledRealPoint t v * b⁻¹ := by
    change M.dilationHom (t : ℝ)⁻¹ (M.latticeReal v * σ⁻¹) = _
    rw [map_mul,map_inv]
    rfl
  change _ = ((M.yAxis ((y' : ℝ)/t) * M.xAxis ((r.1 : ℝ)/t) *
    M.dilate (t : ℝ)⁻¹ (M.latticeReal r.2.val * σ⁻¹)) *
    (M.xAxis ((x : ℝ)/t) * M.yAxis ((s.1 : ℝ)/t) *
    M.dilate (t : ℝ)⁻¹ (M.latticeReal s.2.val * σ⁻¹))⁻¹).coord
  rw [h,h,← mul_assoc _ _ b⁻¹,← mul_assoc _ _ b⁻¹]
  exact congrArg Point.coord (by group)

omit [M.ProductLaws] in
private theorem windowAxis_smooth (i : M.Index) :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun x : ℝ => (M.coordinateAxis i x).coord) := by
  let _ := M.finiteIndex
  apply contDiff_pi.mpr
  intro j
  by_cases h : j = i
  · subst j
    have he : (fun x : ℝ => (M.coordinateAxis i x).coord i) = id := by
      funext x
      simp [coordinateAxis]
    rw [he]
    exact contDiff_id
  · simpa [coordinateAxis,h] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℝ)))

set_option maxHeartbeats 1000000 in
theorem windowArgument_smooth :
    letI := M.finiteIndex
    ContDiff ℝ ∞ M.windowArgument := by
  let _ := M.finiteIndex
  have hmul (f g : M.WindowArgs → M.Index → ℝ) (hf : ContDiff ℝ ∞ f)
      (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ (fun p => ((⟨f p⟩ : M.Point ℝ) * (⟨g p⟩ : M.Point ℝ)).coord) :=
    (contDiff_pi.mpr M.contDiff_productCoord).comp (hf.prodMk hg)
  have hx : ContDiff ℝ ∞ (fun p : M.WindowArgs => p.1.1) := contDiff_fst.comp contDiff_fst
  have hy' : ContDiff ℝ ∞ (fun p : M.WindowArgs => p.1.2) := contDiff_snd.comp contDiff_fst
  have hu : ContDiff ℝ ∞ (fun p : M.WindowArgs => p.2.1) := contDiff_fst.comp contDiff_snd
  have hv : ContDiff ℝ ∞ (fun p : M.WindowArgs => p.2.2) := contDiff_snd.comp contDiff_snd
  have hX := M.windowAxis_smooth M.xIndex
  have hY := M.windowAxis_smooth M.yIndex
  exact hmul _ _ (hmul _ _ (hmul _ _ (hY.comp hy') (hX.comp hu.fst)) hu.snd)
    (hmul _ _ (hmul _ _ (hX.comp hx) (hY.comp hv.fst)) hv.snd).neg

theorem windowArgument_lipschitz (R : ℝ) :
    letI := M.finiteIndex
    ∃ L : ℝ≥0, LipschitzOnWith L M.windowArgument (Metric.closedBall 0 R) := by
  let _ := M.finiteIndex
  exact M.windowArgument_smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : M.WindowArgs) R) (isCompact_closedBall (0 : M.WindowArgs) R)

theorem windowSlots_bound {t : ℕ} (ht : 0 < t) (x : windowSlots t) :
    |(x.val : ℝ)/t| ≤ 1 := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp x.property
  rw [abs_div,abs_of_nonneg (by positivity : (0 : ℝ) ≤ t),
    div_le_iff₀ (by positivity),one_mul,abs_of_nonneg (by exact_mod_cast hl)]
  exact_mod_cast hu.le

/-- The representative map may factor through any cell labels.
R bounds both rows and representatives, and D/J bounds a cell diameter. -/
def WindowApprox (t : ℕ) (σ : M.Point ℝ) (R D : ℝ) (J : ℕ)
    (W : Finset M.IncidenceRow) (rep : W → M.WindowRealRow) : Prop :=
  letI := M.finiteIndex
  ∀ r, ‖M.shiftedWindowRow t σ r.val‖ ≤ R ∧ ‖rep r‖ ≤ R ∧
    dist (M.shiftedWindowRow t σ r.val) (rep r) ≤ D/J

/-- A cell in [0,1) × [-R,R]ⁿ with lower corner p. The two horizontal
coordinates in the vertical factor vanish for vertical rows. -/
def InWindowCell (R : ℝ) (J : ℕ) (p u : M.WindowRealRow) : Prop :=
  u.1 ∈ Set.Ico (0 : ℝ) 1 ∧ u.1 ∈ Set.Ico p.1 (p.1+1/(J : ℝ)) ∧
    ∀ i, u.2 i ∈ Set.Icc (-R) R ∧ u.2 i ∈ Set.Ico (p.2 i) (p.2 i+2*R/J)

omit [M.ProductLaws] in
theorem inWindowCell_norm {R : ℝ} {J : ℕ} {p u : M.WindowRealRow}
    (hR : 1 ≤ R) (hu : M.InWindowCell R J p u) :
    letI := M.finiteIndex
    ‖u‖ ≤ R := by
  let _ := M.finiteIndex
  rw [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hu.1.1]
  refine max_le (hu.1.2.le.trans hR) ((pi_norm_le_iff_of_nonneg (by linarith)).mpr ?_)
  intro i
  rw [Real.norm_eq_abs,abs_le]
  exact (hu.2.2 i).1

omit [M.ProductLaws] in
theorem inWindowCell_dist {R : ℝ} {J : ℕ} {p u v : M.WindowRealRow}
    (hR : 1 ≤ R) (hu : M.InWindowCell R J p u) (hv : M.InWindowCell R J p v) :
    letI := M.finiteIndex
    dist u v ≤ 2*R/J := by
  let _ := M.finiteIndex
  have h (s t a w : ℝ) (hs : s ∈ Set.Ico a (a+w)) (ht : t ∈ Set.Ico a (a+w)) :
      |s-t| ≤ w := abs_le.mpr ⟨by linarith [hs.1,ht.2],by linarith [ht.1,hs.2]⟩
  have hR₀ := zero_le_one.trans hR
  rw [dist_eq_norm,Prod.norm_def]
  refine max_le ((h _ _ _ _ hu.2.1 hv.2.1).trans
    (div_le_div_of_nonneg_right (by linarith) (by positivity))) ?_
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    h _ _ _ _ (hu.2.2 i).2 (hv.2.2 i).2

theorem windowApprox_of_cells {ι : Type*} {R : ℝ} {J t : ℕ}
    {σ : M.Point ℝ} {W : Finset M.IncidenceRow} (cell : W → ι)
    (p rep : ι → M.WindowRealRow) (ht : 0 < t) (hR : 1 ≤ R)
    (hr : ∀ i, M.InWindowCell R J (p i) (rep i))
    (hW : ∀ r : W, M.InWindowCell R J (p (cell r)) (M.shiftedWindowRow t σ r.val)) :
    InWindow t W ∧ M.WindowApprox t σ R (2*R) J W (rep ∘ cell) := by
  constructor
  · intro r h
    have hx : (r.1 : ℝ)/t ∈ Set.Ico (0 : ℝ) 1 := (hW ⟨r,h⟩).1
    rw [Set.mem_Ico,le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity),zero_mul,one_mul] at hx
    exact mem_Ico.mpr (by exact_mod_cast hx)
  · intro r
    exact ⟨M.inWindowCell_norm hR (hW r),M.inWindowCell_norm hR (hr _),
      M.inWindowCell_dist hR (hW r) (hr _)⟩

theorem windowArgument_freeze {t J : ℕ} {σ : M.Point ℝ} {R D : ℝ} {L : ℝ≥0}
    {W V : Finset M.IncidenceRow} {a : W → M.WindowRealRow} {b : V → M.WindowRealRow}
    (ht : 0 < t) (hR : 1 ≤ R) (hD : 0 ≤ D)
    (hL : letI := M.finiteIndex
          LipschitzOnWith L M.windowArgument (Metric.closedBall 0 R))
    (ha : M.WindowApprox t σ R D J W a) (hb : M.WindowApprox t σ R D J V b)
    (x y' : windowSlots t) (r : W) (s : V) :
    letI := M.finiteIndex
    dist (meshNode (M.profileSpacing t) 0 (M.windowDifference x.val y'.val r.val s.val).coord)
      (M.windowArgument (((x.val : ℝ)/t,(y'.val : ℝ)/t),a r,b s)) ≤ L*(D/J) := by
  let _ := M.finiteIndex
  let p := ((x.val : ℝ)/t,(y'.val : ℝ)/t)
  have hmem (u v : M.WindowRealRow) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
      (p,u,v) ∈ Metric.closedBall (0 : M.WindowArgs) R := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def,Prod.norm_def]
    exact max_le (max_le ((windowSlots_bound ht x).trans hR)
      ((windowSlots_bound ht y').trans hR)) (max_le hu hv)
  rw [M.windowArgument_shift t σ]
  apply (hL.dist_le_mul _ (hmem _ _ (ha r).1 (hb s).1)
    _ (hmem _ _ (ha r).2.1 (hb s).2.1)).trans
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg L)
  rw [Prod.dist_eq,dist_self,Prod.dist_eq]
  exact max_le (by positivity) (max_le (ha r).2.2 (hb s).2.2)

end NilpotentActions.GradedModel

open Finset MeasureTheory
open scoped Classical NNReal ENNReal InnerProductSpace
namespace NilpotentActions

section Count
variable {G R : Type*} [Group G] [Countable G]

theorem leftSample_windowLift (t : ℕ) (e : ℤ × R ≃ G) (W : Finset R)
    (k : G → ℂ) (f : EuclideanSpace ℂ W) (z : G) :
    letI : MeasurableSpace G := ⊤
    leftSample Measure.count k (windowLift t e W f) z =
      ∑ y : windowSlots t, ∑ r : W, k (e (y.val,r.val)*z⁻¹) * f r := by
  let _ : MeasurableSpace G := ⊤
  let _ : MeasurableSingletonClass G := ⟨fun _ => trivial⟩
  let a := Equiv.mulRight z⁻¹
  let T := (univ.map (windowEmbed t e W)).map a.toEmbedding
  let F (x : G) := k x * windowLift t e W f (x*z)
  have hF (x) (hx : x ∉ T) : F x = 0 := by
    have h : x*z ∉ univ.map (windowEmbed t e W) := by
      intro h
      exact hx (mem_map.mpr ⟨x*z,h,mul_inv_cancel_right _ _⟩)
    simp only [F,windowLift_support _ _ _ _ _ h,mul_zero]
  have hInt : Integrable F Measure.count := integrable_count_iff.mpr
    (summable_of_ne_finset_zero fun x hx => by rw [hF x hx,norm_zero])
  change (∫ x, F x ∂Measure.count) = _
  rw [integral_countable hInt]
  simp only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul]
  rw [tsum_eq_sum hF,sum_map,sum_map,Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => sum_congr rfl fun r _ => ?_
  change k (windowEmbed t e W (y,r)*z⁻¹) *
    windowLift t e W f (windowEmbed t e W (y,r)*z⁻¹*z) = _
  rw [inv_mul_cancel_right,windowLift_embed]
  rfl

theorem windowCompression_count (t : ℕ) (e : ℤ × R ≃ G) (W : Finset R)
    (e' : ℤ × R ≃ G) (V : Finset R) (k : G → ℂ) (c : ℂ)
    (T : lp (fun _ : G => ℂ) 2 →L[ℂ] lp (fun _ : G => ℂ) 2)
    (hT : letI : MeasurableSpace G := ⊤
          ∀ f z, T f z = leftSample Measure.count k f z) :
    windowCompression t e W e' V (c • T) =
      windowKernel (fun s : V => fun r : W => (t : ℂ)⁻¹ *
        ∑ x : windowSlots t, ∑ y : windowSlots t, c * k (e (y.val,r.val)* (e' (x.val,s.val))⁻¹)) := by
  let _ : MeasurableSpace G := ⊤
  ext f s
  rw [windowCompression_apply,windowKernel_apply]
  change (t : ℂ)⁻¹ * (∑ x : windowSlots t, c * T (windowLift t e W f) (e' (x.val,s.val))) = _
  simp only [hT,leftSample_windowLift,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm (s := (univ : Finset W))]
  exact sum_congr rfl fun x _ => sum_comm

end Count

section Norm

theorem windowCompression_error {R G : Type*} {t : ℕ} (ht : 0 < t)
    (e : ℤ × R ≃ G) (W : Finset R) (e' : ℤ × R ≃ G) (V : Finset R)
    (c : ℂ) (T U : lp (fun _ : G => ℂ) 2 →L[ℂ] lp (fun _ : G => ℂ) 2) :
    ‖windowCompression t e W e' V (c • T) - windowCompression t e W e' V (c • U)‖ ≤
      ‖c‖ * ‖T-U‖ := by
  have he : windowCompression t e W e' V (c • T) - windowCompression t e W e' V (c • U) =
      windowCompression t e W e' V (c • (T-U)) := by
    rw [smul_sub]
    unfold windowCompression
    rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub,smul_sub]
  rw [he,← norm_smul]
  exact windowCompression_norm _ e W e' V ht _

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem windowKernel_error {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX : (Fintype.card X : ℝ) ≤ A) (hY : (Fintype.card Y : ℝ) ≤ A)
    (K H : X → Y → ℂ) (h : ∀ x y, ‖K x y-H x y‖ ≤ B) :
    ‖windowKernel K - windowKernel H‖ ≤ A*B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  have he (x : X) : ‖(windowKernel K - windowKernel H) f x‖ ≤ B * ∑ y, ‖f y‖ := by
    change ‖windowKernel K f x - windowKernel H f x‖ ≤ _
    rw [windowKernel_apply,windowKernel_apply,← sum_sub_distrib,mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
    rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (h x y) (by positivity)
  have hcs := sum_mul_sq_le_sq_mul_sq (s := (univ : Finset Y))
    (fun _ => (1 : ℝ)) (fun y => ‖f y‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hcs
  rw [← EuclideanSpace.norm_sq_eq] at hcs
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _ : X, (B*∑ y, ‖f y‖)^2 :=
      sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (he x) _
    _ ≤ A*(B^2*(A*‖f‖^2)) := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_pow]
      exact mul_le_mul hX (mul_le_mul_of_nonneg_left
        (hcs.trans (mul_le_mul_of_nonneg_right hY (sq_nonneg _))) (sq_nonneg _))
          (by positivity) hA
    _ = _ := by ring

theorem windowAverage_error {q t : ℕ} (hq : 1 ≤ q) (ht : 0 < t) {E : ℝ}
    (f g : ↥(windowSlots t) → ↥(windowSlots t) → ℂ)
    (h : ∀ x y, ‖f x y - g x y‖ ≤ ((t : ℝ)^q)⁻¹ * E) :
    ‖(t : ℂ)⁻¹ * (∑ x, ∑ y, f x y) - (t : ℂ)⁻¹ * (∑ x, ∑ y, g x y)‖ ≤
      E/(t : ℝ)^(q-1) := by
  rw [← mul_sub,norm_mul,norm_inv,Complex.norm_natCast,← sum_sub_distrib]
  calc
    _ ≤ (t : ℝ)⁻¹ * ∑ _x : windowSlots t, ∑ _y : windowSlots t, ((t : ℝ)^q)⁻¹ * E := by
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_))
        (by positivity)
      rw [← sum_sub_distrib]
      exact (norm_sum_le _ _).trans (sum_le_sum fun y _ => h x y)
    _ = _ := by
      simp only [sum_const,card_univ,windowSlots_fintype,nsmul_eq_mul]
      rw [show (t : ℝ)^q = (t : ℝ)^(q-1)*t by rw [← pow_succ,Nat.sub_add_cancel hq]]
      field_simp

end Norm

end NilpotentActions

namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

def windowProfileTerm (ψ : ℝ → ℝ) (B : ℝ) (ρ : (M.Index → ℝ) → ℝ) (Q t : ℕ)
    (u v : M.WindowRealRow) (r s : M.IncidenceRow) (x y' : windowSlots t) : ℂ :=
  windowScalar ψ B t * ((((t : ℂ)^M.homogeneousDimension)⁻¹ *
    (M.horizontalSmoothProfile ψ ρ Q
      (M.windowArgument (((x.val : ℝ)/t,(y'.val : ℝ)/t),u,v)) : ℂ)) *
    ∑ q ∈ Icc 1 Q, M.latticeHorizontalOrder q (M.windowDifference x.val y'.val r s).coord)

def windowProfileEntry (ψ : ℝ → ℝ) (B : ℝ) (ρ : (M.Index → ℝ) → ℝ) (Q t : ℕ)
    {W V : Finset M.IncidenceRow} (a : W → M.WindowRealRow) (b : V → M.WindowRealRow)
    (s : V) (r : W) : ℂ :=
  (t : ℂ)⁻¹ * ∑ x : windowSlots t, ∑ y' : windowSlots t,
    M.windowProfileTerm ψ B ρ Q t (a r) (b s) r.val s.val x y'

def frozenProfile (ψ : ℝ → ℝ) (B : ℝ) (ρ : (M.Index → ℝ) → ℝ) (Q t : ℕ)
    {W V : Finset M.IncidenceRow} (a : W → M.WindowRealRow) (b : V → M.WindowRealRow) :
    EuclideanSpace ℂ W →L[ℂ] EuclideanSpace ℂ V :=
  windowKernel (M.windowProfileEntry ψ B ρ Q t a b)

omit [M.ProductLaws] [M.AxisLaws] [M.BracketLaws] in
theorem windowDimension_pos : 1 ≤ M.homogeneousDimension := by
  let _ := M.finiteIndex
  unfold homogeneousDimension
  rw [← M.xWeight]
  exact single_le_sum (fun (_ : M.Index) _ => Nat.zero_le _) (mem_univ M.xIndex)

variable {ψ : ℝ → ℝ} {B : ℝ} {ρ : (M.Index → ℝ) → ℝ} {Q t J : ℕ}
  {W V : Finset M.IncidenceRow} {a : W → M.WindowRealRow} {b : V → M.WindowRealRow}
  {K N L : ℝ≥0} {S P R D : ℝ}

omit [M.AxisLaws] [M.BracketLaws] in
/-- A row has mass (U t^(𝖖-1))⁻¹. Relative to that mass the kernel is U times
the average in x and y'. The arithmetic part still uses integral rows. -/
theorem windowProfile_probability (ht : 0 < t) (U : ℝ) (s : V) (r : W) :
    ((U : ℂ) * (t : ℂ)^(M.homogeneousDimension-1)) * M.windowProfileEntry ψ B ρ Q t a b s r =
      (U : ℂ) * ((t : ℂ)^2)⁻¹ * ∑ x : windowSlots t, ∑ y' : windowSlots t,
        windowScalar ψ B t * (M.horizontalSmoothProfile ψ ρ Q
          (M.windowArgument (((x.val : ℝ)/t,(y'.val : ℝ)/t),a r,b s)) : ℂ) *
        ∑ q ∈ Icc 1 Q, M.latticeHorizontalOrder q (M.windowDifference x.val y'.val r.val s.val).coord := by
  have he : (t : ℂ)^M.homogeneousDimension = (t : ℂ)^(M.homogeneousDimension-1) * t := by
    rw [← pow_succ,Nat.sub_add_cancel M.windowDimension_pos]
  unfold windowProfileEntry
  rw [← mul_assoc,mul_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun y' _ => ?_
  rw [windowProfileTerm,he]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp

set_option maxHeartbeats 1400000 in
theorem windowProfile_compression (hQ : 1 ≤ Q) (hReg : M.HorizontalRegular ψ ρ S K N)
    (σ : M.Point ℝ) (W V : Finset M.IncidenceRow)
    (A : M.LatticeL2 →L[ℂ] M.LatticeL2)
    (hA : letI : MeasurableSpace (M.Point ℤ) := ⊤
          ∀ f z, A f z = leftSample Measure.count
            (fun g : M.Point ℤ => M.horizontalLiftSum ψ
              (fun u => (M.dilatedProfile Q ρ u : ℂ)) t Q g.coord) f z) :
    windowCompression t (M.integralRowChart true) W (M.integralRowChart false) V
      (windowScalar ψ B t • A) =
      M.frozenProfile ψ B ρ Q t (fun r : W => M.shiftedWindowRow t σ r.val)
        (fun s : V => M.shiftedWindowRow t σ s.val) := by
  let _ := M.finiteIndex
  let _ : Countable (M.Point ℤ) :=
    (show Function.Injective (GradedModel.Point.coord : M.Point ℤ → M.Index → ℤ) by
      intro x y h; cases x; cases y; cases h; rfl).countable
  rw [windowCompression_count _ _ _ _ _ _ _ _ hA,frozenProfile]
  apply congrArg windowKernel
  funext s r
  unfold windowProfileEntry
  apply congrArg ((t : ℂ)⁻¹ * ·)
  refine sum_congr rfl fun x _ => sum_congr rfl fun y' _ => ?_
  change windowScalar ψ B t * M.horizontalLiftSum ψ (fun u => (M.dilatedProfile Q ρ u : ℂ))
    t Q (M.windowDifference x.val y'.val r.val s.val).coord = _
  rw [windowProfileTerm,M.horizontalLiftSum_eq_profile,sampledProfile,(hReg Q hQ).1,
    M.windowArgument_shift t σ,Complex.ofReal_natCast]

def windowProfileExponent : ℕ :=
  letI := M.finiteIndex
  M.homogeneousDimension+d+(Fintype.card M.Index+1)

variable {σ : M.Point ℝ}

set_option maxHeartbeats 1500000 in
theorem windowProfileTerm_error (hQ : 1 ≤ Q) (ht : 0 < t)
    (hReg : M.HorizontalRegular ψ ρ S K N) (hP : ‖windowScalar ψ B t‖ ≤ P)
    (hR : 1 ≤ R) (hD : 0 ≤ D)
    (hL : letI := M.finiteIndex
          LipschitzOnWith L M.windowArgument (Metric.closedBall 0 R))
    (ha : M.WindowApprox t σ R D J W a) (hb : M.WindowApprox t σ R D J V b)
    (r : W) (s : V) (x y' : windowSlots t) :
    ‖M.windowProfileTerm ψ B ρ Q t (M.shiftedWindowRow t σ r.val)
        (M.shiftedWindowRow t σ s.val) r.val s.val x y' -
      M.windowProfileTerm ψ B ρ Q t (a r) (b s) r.val s.val x y'‖ ≤
      ((t : ℝ)^M.homogeneousDimension)⁻¹ *
        ((P*K*L*D) * ((Q : ℝ)^M.windowProfileExponent/J)) := by
  let _ := M.finiteIndex
  have hP₀ := (norm_nonneg _).trans hP
  have he := M.windowArgument_freeze ht hR hD hL ha hb x y' r s
  rw [M.windowArgument_shift t σ] at he
  have hf := ((hReg Q hQ).2.2.1.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left he (NNReal.coe_nonneg _))
  rw [dist_eq_norm,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_natCast] at hf
  unfold windowProfileTerm
  rw [← mul_sub,← sub_mul,← mul_sub,← Complex.ofReal_sub,norm_mul,norm_mul,norm_mul,
    norm_inv,norm_pow,Complex.norm_natCast,Complex.norm_real]
  refine (mul_le_mul hP (mul_le_mul (mul_le_mul_of_nonneg_left hf (by positivity))
    (M.latticeHorizontalOrder_sum_bound Q _) (norm_nonneg _) (by positivity))
    (by positivity) hP₀).trans_eq ?_
  unfold windowProfileExponent
  rw [pow_add _ (M.homogeneousDimension+d)]
  ring

set_option maxHeartbeats 1500000 in
theorem frozenProfile_error {U : ℝ} (hU : 0 ≤ U) (hQ : 1 ≤ Q) (ht : 0 < t)
    (hReg : M.HorizontalRegular ψ ρ S K N) (hP : ‖windowScalar ψ B t‖ ≤ P)
    (hR : 1 ≤ R) (hD : 0 ≤ D)
    (hL : letI := M.finiteIndex
          LipschitzOnWith L M.windowArgument (Metric.closedBall 0 R))
    (hW : (W.card : ℝ) ≤ U*(t : ℝ)^(M.homogeneousDimension-1))
    (hV : (V.card : ℝ) ≤ U*(t : ℝ)^(M.homogeneousDimension-1))
    (ha : M.WindowApprox t σ R D J W a) (hb : M.WindowApprox t σ R D J V b) :
    ‖M.frozenProfile ψ B ρ Q t (fun r : W => M.shiftedWindowRow t σ r.val)
        (fun s : V => M.shiftedWindowRow t σ s.val) - M.frozenProfile ψ B ρ Q t a b‖ ≤
      (U*P*K*L*D)*((Q : ℝ)^M.windowProfileExponent/J) := by
  have hP₀ := (norm_nonneg _).trans hP
  let E := (P*K*L*D)*((Q : ℝ)^M.windowProfileExponent/J)
  let F := (t : ℝ)^(M.homogeneousDimension-1)
  have hF : 0 < F := by dsimp [F]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hXV : (Fintype.card V : ℝ) ≤ U*F := by simpa only [Fintype.card_coe] using hV
  have hYW : (Fintype.card W : ℝ) ≤ U*F := by simpa only [Fintype.card_coe] using hW
  have he : (U*F)*(E/F) = (U*P*K*L*D)*((Q : ℝ)^M.windowProfileExponent/J) := by
    rw [mul_assoc,mul_div_cancel₀ _ hF.ne']
    unfold E
    ring
  rw [← he]
  refine windowKernel_error (by positivity) (by positivity) hXV hYW _ _ ?_
  intro s r
  exact windowAverage_error M.windowDimension_pos ht _ _
    (M.windowProfileTerm_error hQ ht hReg hP hR hD hL ha hb r s)

set_option maxHeartbeats 1800000 in
theorem compressed_profile_error_of_regular {U c C : ℝ}
    (hU : 0 ≤ U) (hC : 1 ≤ C) (hQ : 2 ≤ Q) (ht : 0 < t) (htQ : C*(Q : ℝ)^C ≤ t)
    (hψ : ∀ x, 0 ≤ ψ x) (h1 : ∀ x, |x| ≤ 1 → ψ x = 1) (hB : 1 ≤ B)
    (hReg : M.HorizontalRegular ψ ρ S K N) (hScale : M.HorizontalScaleEstimate ψ B ρ c C)
    (hP : ‖windowScalar ψ B t‖ ≤ P)
    (hR : 1 ≤ R) (hD : 0 ≤ D)
    (hL : letI := M.finiteIndex
          LipschitzOnWith L M.windowArgument (Metric.closedBall 0 R))
    (hW : InWindow t W) (hV : InWindow t V)
    (hW' : (W.card : ℝ) ≤ U*(t : ℝ)^(M.homogeneousDimension-1))
    (hV' : (V.card : ℝ) ≤ U*(t : ℝ)^(M.homogeneousDimension-1))
    (ha : M.WindowApprox t σ R D J W a) (hb : M.WindowApprox t σ R D J V b) :
    ‖(M.windowIncidence t W V).adjoint - M.frozenProfile ψ B ρ Q t a b‖ ≤
      (P*C+U*P*K*L*D)*((Q : ℝ)^(-c) + (Q : ℝ)^M.windowProfileExponent/J) := by
  let _ : MeasurableSpace (M.Point ℤ) := ⊤
  obtain ⟨T,A,Φ₁,Φ₂,hT,hA,_,_,he⟩ := hScale hQ htQ
  have hP₀ := (norm_nonneg _).trans hP
  have hC₀ := zero_le_one.trans hC
  have hQ₁ : 1 ≤ Q := by omega
  have he' : ‖T-A‖ ≤ C*(Q : ℝ)^(-c) := (le_add_of_nonneg_right (norm_nonneg _)).trans he
  rw [M.sample_compression hψ h1 hB ht hW hV T hT]
  rw [← dist_eq_norm]
  apply (dist_triangle _ (windowCompression t (M.integralRowChart true) W
    (M.integralRowChart false) V (windowScalar ψ B t • A)) _).trans
  rw [dist_eq_norm,dist_eq_norm]
  have h₁ := (windowCompression_error ht (M.integralRowChart true) W (M.integralRowChart false)
    V (windowScalar ψ B t) T A).trans (mul_le_mul hP he' (norm_nonneg _) hP₀)
  have h₂ := M.frozenProfile_error hU hQ₁ ht hReg hP hR hD hL hW' hV' ha hb
  rw [← M.windowProfile_compression hQ₁ hReg σ W V A hA] at h₂
  apply (add_le_add h₁ h₂).trans
  rw [add_mul,mul_assoc P C]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity)) hC₀) hP₀)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))

set_option maxHeartbeats 1800000 in
/-- The scale threshold and the coefficient
of the error depend on the profile and the fixed geometry. They are uniform
in the shift, denominator cutoff, scale, partition, and representatives. -/
theorem compressed_profile_error
    (ψ : ℝ → ℝ) (hψd : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ ψ x)
    (h1 : ∀ x, |x| ≤ 1 → ψ x = 1)
    {B : ℝ} (hB : 1 ≤ B) (hψS : ∀ x, B < |x| → ψ x = 0)
    (ρ : (M.Index → ℝ) → ℝ) (H N : ℝ≥0) (hρd : letI := M.finiteIndex; ContDiff ℝ 1 ρ)
    (hρL : letI := M.finiteIndex; LipschitzWith H ρ) (hρ : ∀ x, 0 ≤ ρ x) (hρN : ∀ x, ‖ρ x‖ ≤ N)
    (hρM : letI := M.finiteIndex; (∫ x, ρ x) = 1)
    {F : ℝ} (hF : 1 ≤ F) (hρS : letI := M.finiteIndex; ∀ x, F < ‖x‖ → ρ x = 0)
    {U : ℝ} (hU : 0 ≤ U) (hR : 1 ≤ R) (hD : 0 ≤ D) :
    ∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∃ E ≥ (0 : ℝ),
      ∀ {Q t J : ℕ}, 2 ≤ Q → 0 < t → C*(Q : ℝ)^C ≤ t → 0 < J →
      ∀ {σ : M.Point ℝ} {W V : Finset M.IncidenceRow}
        {a : W → M.WindowRealRow} {b : V → M.WindowRealRow},
        InWindow t W → InWindow t V →
        (W.card : ℝ) ≤ U*(t : ℝ)^(M.homogeneousDimension-1) →
        (V.card : ℝ) ≤ U*(t : ℝ)^(M.homogeneousDimension-1) →
        M.WindowApprox t σ R D J W a → M.WindowApprox t σ R D J V b →
        ‖(M.windowIncidence t W V).adjoint - M.frozenProfile ψ B ρ Q t a b‖ ≤
          E*((Q : ℝ)^(-c) + (Q : ℝ)^M.windowProfileExponent/J) := by
  obtain ⟨c,hc,C,hC,S,_,K,hReg,hScale,_⟩ := M.horizontalSingle ψ hψd hψ (h1 0 (by simp))
    (zero_le_one.trans hB) hψS ρ H N hρd hρL hρ hρN hρM hF hρS
  obtain ⟨P,hP₀,hP⟩ := windowScalar_bound ψ hψd.continuous hB
  obtain ⟨L,hL⟩ := M.windowArgument_lipschitz R
  have hC₀ := zero_le_one.trans hC
  refine ⟨c,hc,C,hC,P*C+U*P*K*L*D,by positivity,?_⟩
  intro Q t J hQ ht htQ _ σ W V a b hW hV hW' hV' ha hb
  exact M.compressed_profile_error_of_regular hU hC hQ ht htQ hψ h1 hB hReg hScale
    (hP t ht) hR hD hL hW hV hW' hV' ha hb

end NilpotentActions.GradedModel
end

noncomputable section
open MeasureTheory
open scoped Classical ContDiff ENNReal
namespace NilpotentActions

def rowAsPi (ι : Type*) : ℝ × (ι → ℝ) ≃ᵐ (Option ι → ℝ) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => ℝ)).symm

theorem rowAsPi_volume (ι : Type*) [Fintype ι] : MeasurePreserving (rowAsPi ι) := by
  have he : MeasurePreserving
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => ℝ)).symm :=
    ⟨MeasurableEquiv.measurable _,Measure.pi_map_piOptionEquivProd
      (β := fun _ : Option ι => ℝ) (fun _ => volume)⟩
  exact he.comp Measure.measurePreserving_swap

def edgeAsPi (ι : Type*) : (ℝ × ℝ) × (ι → ℝ) ≃ᵐ (Option (Option ι) → ℝ) :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl ℝ).prodCongr (rowAsPi ι)).trans (rowAsPi (Option ι)))

theorem edgeAsPi_volume (ι : Type*) [Fintype ι] : MeasurePreserving (edgeAsPi ι) :=
  (rowAsPi_volume (Option ι)).comp
    (((MeasurePreserving.id (volume : Measure ℝ)).prod (rowAsPi_volume ι)).comp
      volume_preserving_prodAssoc)

theorem edgeAsPi_none {ι : Type*} (p : (ℝ × ℝ) × (ι → ℝ)) : edgeAsPi ι p none = p.1.1 := rfl
theorem edgeAsPi_horizontal {ι : Type*} (p : (ℝ × ℝ) × (ι → ℝ)) :
    edgeAsPi ι p (some none) = p.1.2 := rfl
theorem edgeAsPi_vertical {ι : Type*} (p : (ℝ × ℝ) × (ι → ℝ)) (i : ι) :
    edgeAsPi ι p (some (some i)) = p.2 i := rfl

theorem edgeAsPi_symm_apply {ι : Type*} (z : Option (Option ι) → ℝ) :
    (edgeAsPi ι).symm z = ((z none,z (some none)),fun i => z (some (some i))) := by
  apply (edgeAsPi ι).injective
  rw [MeasurableEquiv.apply_symm_apply]
  funext k
  rcases k with _|(_|i) <;> rfl

theorem smooth_edgeAsPi (ι : Type*) [Fintype ι] :
    ContDiff ℝ ∞ (edgeAsPi ι) := by
  apply contDiff_pi.mpr
  rintro (_|(_|i))
  · simp only [edgeAsPi_none]; fun_prop
  · simp only [edgeAsPi_horizontal]; fun_prop
  · simp only [edgeAsPi_vertical]; fun_prop

theorem smooth_edgeAsPi_symm (ι : Type*) [Fintype ι] :
    ContDiff ℝ ∞ (edgeAsPi ι).symm := by
  change ContDiff ℝ ∞ (fun z => (edgeAsPi ι).symm z)
  simp only [edgeAsPi_symm_apply]
  fun_prop

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
local instance edgeIndexFintype : Fintype M.Index := M.finiteIndex

abbrev EdgeAxis := Option (Option M.verticalIndices)
abbrev EdgeSpace := M.EdgeAxis → ℝ

theorem edgeSwitch_volume : MeasurePreserving M.edgeSwitch := by
  let φ (p : ℝ × ℝ) (u : M.CutoffVertical) := M.cutoffV (M.cutoffYX p.2 p.1 u)
  have hc : Continuous (fun z : M.IncidenceEdge => (z.1.2,z.1.1,z.2)) :=
    continuous_fst.snd.prodMk (continuous_fst.fst.prodMk continuous_snd)
  have hm : Measurable (Function.uncurry φ) := (M.continuous_switch.comp hc).measurable
  have hs : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) := Measure.measurePreserving_swap
  refine hs.skew_product hm (Filter.Eventually.of_forall fun p => ?_)
  have he : φ p = M.verticalLeftMap (M.rowSwitchFactor p.swap) := by
    funext u
    exact M.cutoffV_eq_leftMap _ _ _
  rw [he]
  exact (M.verticalLeftMap_preserves _).map_eq

/-- Right translation by a fixed vertical element on normalized edge coordinates. -/
def edgeTranslate (w : M.CutoffVertical) (p : M.IncidenceEdge) : M.IncidenceEdge :=
  (p.1,M.verticalRealCoordinates.symm
    (M.verticalRealCoordinates p.2 * M.verticalRealCoordinates w))

theorem edgeTranslate_volume (w : M.CutoffVertical) :
    MeasurePreserving (M.edgeTranslate w) := by
  have h := M.verticalTranslate_preserves (M.verticalRealCoordinates w)
  rw [show Fintype.ofFinite M.verticalIndices = (inferInstance : Fintype M.verticalIndices) from
    Subsingleton.elim _ _] at h
  exact (MeasurePreserving.id (volume : Measure (ℝ × ℝ))).prod h

theorem edgeTranslate_cancel (w : M.CutoffVertical) (p : M.IncidenceEdge) :
    M.edgeTranslate (-w) (M.edgeTranslate w p) = p := by
  have hi : M.verticalRealCoordinates (-w) = (M.verticalRealCoordinates w)⁻¹ := by
    apply M.verticalRealCoordinates.symm.injective
    rw [Equiv.symm_apply_apply]
    exact congrArg Neg.neg (M.verticalRealCoordinates.symm_apply_apply w).symm
  simp only [edgeTranslate,Equiv.apply_symm_apply,hi,mul_inv_cancel_right,Equiv.symm_apply_apply]

def edgeChart (flip : Bool) (w : M.CutoffVertical) (z : M.EdgeSpace) : M.EdgeSpace :=
  let p := M.edgeTranslate w ((edgeAsPi M.verticalIndices).symm z)
  edgeAsPi M.verticalIndices (if flip then M.edgeSwitch p else p)

theorem edgeChart_volume (flip : Bool) (w : M.CutoffVertical) :
    MeasurePreserving (M.edgeChart flip w) := by
  have hp := edgeAsPi_volume M.verticalIndices
  have ht := (M.edgeTranslate_volume w).comp hp.symm
  cases flip
  · exact hp.comp ht
  · exact hp.comp (M.edgeSwitch_volume.comp ht)

theorem edgeChart_cancel (w : M.CutoffVertical) (z : M.EdgeSpace) :
    M.edgeChart false (-w) (M.edgeChart false w z) = z := by
  simp [edgeChart,M.edgeTranslate_cancel]

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

section Mesh

variable {ι : Type*} [Fintype ι]

theorem meshCell_in_box {h a : ι → ℝ} {B ε : ℝ} {m : ι → ℤ}
    (hh : ∀ i, 0 < h i) (hε : ε ≤ 1) (hwidth : ∀ i, h i ≤ ε)
    (hm : m ∈ meshIndices h a B) :
    meshCell h a m ⊆ originBox (B+1) := by
  intro x hx i _
  obtain ⟨h₀,h₁⟩ := (mem_meshIndices hh).mp hm i
  obtain ⟨hx₀,hx₁⟩ := hx i (Set.mem_univ i)
  exact ⟨h₀.trans hx₀,hx₁.le.trans (add_le_add h₁ ((hwidth i).trans hε))⟩

theorem meshNode_in_box {h a : ι → ℝ} {B : ℝ} {m : ι → ℤ} (hh : ∀ i, 0 < h i)
    (hm : m ∈ meshIndices h a B) :
    meshNode h a m ∈ originBox (B+1) := by
  intro i _
  obtain ⟨h₀,h₁⟩ := (mem_meshIndices hh).mp hm i
  exact ⟨h₀,h₁.trans (by linarith)⟩

/-- Any integrable majorant of the difference between the integrand and
its value at the lower corner bounds the total quadrature error. -/
theorem meshError_majorant {F : (ι → ℝ) → ℂ} (hF : Integrable F)
    {B : ℝ} (hs : Function.support F ⊆ originBox B)
    (h a : ι → ℝ) (hh : ∀ i, 0 < h i) {ε : ℝ} (hε : ε ≤ 1) (hwidth : ∀ i, h i ≤ ε)
    {G : (ι → ℝ) → ℝ} (hG : Integrable G) (hg : ∀ x, 0 ≤ G x)
    (hov : ∀ m ∈ meshIndices h a B, ∀ x ∈ meshCell h a m,
      ‖F x - F (meshNode h a m)‖ ≤ G x) :
    ‖(∫ x, F x)-(∏ i, (h i : ℂ))*∑ m ∈ meshIndices h a B, F (meshNode h a m)‖ ≤
      ∫ x, G x := by
  let S := meshIndices h a B
  let V : Set (ι → ℝ) := ⋃ m ∈ S, meshCell h a m
  have hV : originBox B ⊆ V := by
    intro x hx
    obtain ⟨m,hm,_⟩ := meshCell_existsUnique h a hh x
    refine Set.mem_iUnion₂.mpr ⟨m,(mem_meshIndices hh).mpr fun i => ?_,hm⟩
    have hi := hx i (Set.mem_univ i)
    have hmi := hm i (Set.mem_univ i)
    have hsmall := (hwidth i).trans hε
    exact ⟨by linarith [hi.1,hmi.2],hmi.1.trans hi.2⟩
  have hDis : Set.PairwiseDisjoint (↑S) (meshCell h a) := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun x hxi hxj =>
      hij ((meshCell_existsUnique h a hh x).unique hxi hxj)
  have hMeas (m : ι → ℤ) (_ : m ∈ S) : MeasurableSet (meshCell h a m) := measurableSet_meshCell h a m
  have hI : (∫ x, F x) = ∑ m ∈ S, ∫ x in meshCell h a m, F x := by
    rw [← integral_biUnion_finset S hMeas hDis (fun _ _ => hF.integrableOn),← setIntegral_univ]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (Set.subset_univ V)
      (fun x hx => Classical.byContradiction fun hne => hx.2 (hV (hs hne)))
  rw [hI,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  trans ∑ m ∈ S, ∫ x in meshCell h a m, G x
  · refine sum_le_sum fun m hm => ?_
    have hvol := meshCell_volume h a m (fun i => (hh i).le)
    have : IsFiniteMeasure ((volume : Measure (ι → ℝ)).restrict (meshCell h a m)) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,hvol]; exact ENNReal.ofReal_lt_top⟩
    have hN : (∫ _ in meshCell h a m, F (meshNode h a m)) =
        (∏ i, (h i : ℂ))*F (meshNode h a m) := by
      rw [integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
        hvol,ENNReal.toReal_ofReal (prod_nonneg fun i _ => (hh i).le),
        Complex.real_smul,Complex.ofReal_prod]
    rw [← hN,← integral_sub hF.integrableOn (integrable_const _)]
    exact norm_integral_le_of_norm_le hG.integrableOn
      ((ae_restrict_mem (hMeas m hm)).mono fun x hx => hov m hm x hx)
  · rw [← integral_biUnion_finset S hMeas hDis (fun _ _ => hG.integrableOn)]
    exact setIntegral_le_integral hG (Filter.Eventually.of_forall hg)

end Mesh

section Faces

variable {ι β : Type*} [Fintype ι] [Fintype β]

def meshFaceBands (T : β → (ι → ℝ) → (ι → ℝ)) (i : β → ι) (a : β → ℝ)
    (R r : ℝ) : Set (ι → ℝ) :=
  ⋃ b, T b ⁻¹' originBand R (a b) r (i b)

theorem meshFaceBands_measurable {T : β → (ι → ℝ) → (ι → ℝ)}
    (hT : ∀ b, MeasurePreserving (T b)) (i : β → ι) (a : β → ℝ) (R r : ℝ) :
    MeasurableSet (meshFaceBands T i a R r) := by
  apply MeasurableSet.iUnion
  intro b
  apply (hT b).measurable
  apply MeasurableSet.univ_pi
  intro j
  split <;> exact measurableSet_Icc

theorem meshFaceBands_volume {T : β → (ι → ℝ) → (ι → ℝ)}
    (hT : ∀ b, MeasurePreserving (T b)) (i : β → ι) (a : β → ℝ)
    {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) :
    volume (meshFaceBands T i a R r) ≤
      ENNReal.ofReal (Fintype.card β * ((2*R)^(Fintype.card ι-1)*(2*r))) := by
  have hb (b) : volume (T b ⁻¹' originBand R (a b) r (i b)) =
      ENNReal.ofReal ((2*R)^(Fintype.card ι-1)*(2*r)) := by
    have hm : MeasurableSet (originBand R (a b) r (i b)) := by
      apply MeasurableSet.univ_pi
      intro j
      split <;> exact measurableSet_Icc
    rw [(hT b).measure_preimage hm.nullMeasurableSet,originBand_volume hR hr]
  refine (measure_iUnion_fintype_le _ _).trans_eq ?_
  rw [sum_congr rfl (fun b _ => hb b),sum_const,card_univ,nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

theorem meshFaceBands_stable {T : β → (ι → ℝ) → (ι → ℝ)}
    {i : β → ι} {a : β → ℝ} {R r : ℝ} {x y : ι → ℝ}
    (hx : x ∉ meshFaceBands T i a R r) (hb : ∀ b, ‖T b x‖ ≤ R)
    (hL : ∀ b, ‖T b x-T b y‖ ≤ r) (b : β) :
    T b x (i b) < a b ↔ T b y (i b) < a b := by
  have hn : T b x (i b) ∉ Set.Icc (a b-r) (a b+r) := by
    intro h
    apply hx
    refine Set.mem_iUnion.mpr ⟨b,?_⟩
    intro j _
    dsimp only
    by_cases hj : j = i b
    · subst j
      rwa [ite_eq_left rfl]
    · rw [ite_eq_right hj]
      exact abs_le.mp ((norm_le_pi_norm (T b x) j).trans (hb b))
  have hd : |T b x (i b)-T b y (i b)| ≤ r :=
    (norm_le_pi_norm (T b x-T b y) (i b)).trans (hL b)
  obtain ⟨hn₀,hn₁⟩ := abs_le.mp hd
  simp only [Set.mem_Icc,not_and_or,not_le] at hn
  rcases hn with hl | hr <;> constructor <;> intro h <;> linarith

def meshFaceConstant (ι β : Type*) [Fintype ι] [Fintype β] (B R L A : ℝ) : ℝ :=
  (2*(B+1))^Fintype.card ι * L +
    Fintype.card β * ((2*R)^(Fintype.card ι-1)*(2*L)) * (2*A)

/-- The error constant depends on the number of faces and chart bounds,
and is uniform in the positions of the faces and mesh offset. -/
theorem meshError_faces {T : β → (ι → ℝ) → (ι → ℝ)}
    (hT : ∀ b, MeasurePreserving (T b)) (i : β → ι) (a : β → ℝ)
    {B R L A : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hb : ∀ b, ∀ x ∈ originBox (B+1), ‖T b x‖ ≤ R)
    (ht : ∀ b, ∀ x ∈ originBox (B+1), ∀ y ∈ originBox (B+1),
      ‖T b x - T b y‖ ≤ L * ‖x-y‖)
    {F : (ι → ℝ) → ℂ} (hm : Measurable F) (hs : Function.support F ⊆ originBox B)
    (hf : ∀ x, ‖F x‖ ≤ A)
    (hg : ∀ x ∈ originBox (B+1), ∀ y ∈ originBox (B+1),
      (∀ b, T b x (i b) < a b ↔ T b y (i b) < a b) → ‖F x-F y‖ ≤ L * ‖x-y‖)
    (h u : ι → ℝ) (hh : ∀ j, 0 < h j) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1)
    (hwidth : ∀ j, h j ≤ ε) :
    ‖(∫ x, F x)-(∏ j, (h j : ℂ))*∑ m ∈ meshIndices h u B, F (meshNode h u m)‖ ≤
      meshFaceConstant ι β B R L A * ε := by
  let S := originBox (B+1) (ι := ι)
  let V := meshFaceBands T i a R (L*ε)
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hV : MeasurableSet V := meshFaceBands_measurable hT _ _ _ _
  have hSv : volume S = ENNReal.ofReal ((2*(B+1))^Fintype.card ι) :=
    originBox_volume (by positivity)
  have hVv := meshFaceBands_volume hT i a hR (mul_nonneg hL hε₀)
  have hSI : Integrable (S.indicator (fun _ => L*ε)) :=
    (integrableOn_const (hSv.trans_lt ENNReal.ofReal_lt_top).ne).integrable_indicator hS
  have hVI : Integrable (V.indicator (fun _ => 2*A)) :=
    (integrableOn_const (hVv.trans_lt ENNReal.ofReal_lt_top).ne).integrable_indicator hV
  have hF : Integrable F := by
    have hM : MeasurableSet (originBox B (ι := ι)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hI : Integrable ((originBox B (ι := ι)).indicator (fun _ => A)) :=
      (integrableOn_const ((originBox_volume hB).trans_lt ENNReal.ofReal_lt_top).ne).integrable_indicator hM
    apply hI.mono' hm.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ originBox B
    · rw [Set.indicator_of_mem hx]
      exact hf x
    · rw [Set.indicator_of_notMem hx,show F x = 0 from Classical.byContradiction fun hn => hx (hs hn),
        norm_zero]
  have hG (x : ι → ℝ) : 0 ≤ S.indicator (fun _ => L*ε) x :=
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have hH (x : ι → ℝ) : 0 ≤ V.indicator (fun _ => 2*A) x :=
    Set.indicator_nonneg (fun _ _ => by positivity) _
  refine (meshError_majorant hF hs h u hh hε hwidth (hSI.add hVI)
    (fun x => add_nonneg (hG x) (hH x)) ?_).trans ?_
  · intro m hmem x hx
    have hxS := meshCell_in_box hh hε hwidth hmem hx
    have hyS := meshNode_in_box hh hmem
    have hd := meshCell_norm_sub_node h u m hε₀ hwidth hx
    rw [Pi.add_apply]
    by_cases hxV : x ∈ V
    · rw [Set.indicator_of_mem hxV,two_mul]
      exact (norm_sub_le _ _).trans ((add_le_add (hf _) (hf _)).trans (le_add_of_nonneg_left (hG x)))
    · have hst := meshFaceBands_stable hxV (fun b => hb b x hxS)
        (fun b => (ht b x hxS _ hyS).trans (mul_le_mul_of_nonneg_left hd hL))
      exact (hg x hxS _ hyS hst).trans ((mul_le_mul_of_nonneg_left hd hL).trans
        (by rw [Set.indicator_of_mem (show x ∈ S from hxS)]; exact le_add_of_nonneg_right (hH x)))
  · simp only [Pi.add_apply]
    rw [integral_add hSI hVI,integral_indicator_const _ hS,integral_indicator_const _ hV,
      smul_eq_mul,smul_eq_mul,Measure.real,hSv,ENNReal.toReal_ofReal (by positivity),Measure.real]
    have hv := ENNReal.toReal_mono ENNReal.ofReal_ne_top hVv
    rw [ENNReal.toReal_ofReal (by positivity)] at hv
    refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 2*A))).trans_eq ?_
    unfold meshFaceConstant
    ring

end Faces

end NilpotentActions
end

noncomputable section
open MeasureTheory
open scoped Classical ContDiff NNReal
namespace NilpotentActions

theorem smooth_mesh_bounds {β W E F : Type*} [Fintype β]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [ProperSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : β → W × E → F) (hf : ∀ b, ContDiff ℝ ∞ (f b)) (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b w, ‖w‖ ≤ 1 → ∀ x, ‖x‖ ≤ B →
      ‖f b (w,x)‖ ≤ K ∧ ∀ y, ‖y‖ ≤ B → ‖f b (w,x)-f b (w,y)‖ ≤ K * ‖x-y‖ := by
  let S := Metric.closedBall (0 : W × E) (max 1 B)
  have hc : IsCompact S := isCompact_closedBall _ _
  have hb (b : β) := hc.exists_bound_of_continuousOn (hf b).continuous.continuousOn
  have hl (b : β) := (hf b).contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : W × E) (max 1 B)) hc
  choose A hA using hb
  choose L hL using hl
  let K := Finset.univ.sup (fun b => max (A b).toNNReal (L b))
  refine ⟨K,K.property,?_⟩
  intro b w hw x hx
  have hm (z : E) (hz : ‖z‖ ≤ B) : (w,z) ∈ S := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le_max hw hz
  have hK : max (A b).toNNReal (L b) ≤ K := Finset.le_sup
    (f := fun i => max (A i).toNNReal (L i)) (Finset.mem_univ b)
  constructor
  · exact (hA b _ (hm x hx)).trans (Real.le_coe_toNNReal _ |>.trans
      (NNReal.coe_le_coe.mpr ((le_max_left _ _).trans hK)))
  · intro y hy
    have h := (hL b).dist_le_mul _ (hm x hx) _ (hm y hy)
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm,dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr ((le_max_right _ _).trans hK)) (norm_nonneg _))

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
local instance smoothEdgeIndex : Fintype M.Index := M.finiteIndex

theorem smooth_edgeTranslate :
    ContDiff ℝ ∞ (fun p : M.CutoffVertical × M.IncidenceEdge => M.edgeTranslate p.1 p.2) := by
  let a := fun p : M.CutoffVertical × M.IncidenceEdge => (M.verticalRealCoordinates p.2.2).val
  let b := fun p : M.CutoffVertical × M.IncidenceEdge => (M.verticalRealCoordinates p.1).val
  have h := M.smooth_product_path a b (M.smooth_cutoffVertical.comp contDiff_snd.snd)
    (M.smooth_cutoffVertical.comp contDiff_fst)
  apply contDiff_snd.fst.prodMk
  apply contDiff_pi.mpr
  intro i
  exact (contDiff_apply ℝ (fun _ : M.Index => ℝ) i.val).comp h

omit [M.ProductLaws] in
theorem smooth_edge_composition {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : M.Point ℝ → F) (hf : ContDiff ℝ ∞ (fun z : M.Index → ℝ => f ⟨z⟩))
    (g : ℝ → ℝ → M.CutoffVertical → M.Point ℝ)
    (hg : ContDiff ℝ ∞ (fun p : ℝ × ℝ × M.CutoffVertical => (g p.2.1 p.1 p.2.2).coord)) :
    ContDiff ℝ ∞ (fun p : M.IncidenceEdge => f (g p.1.2 p.1.1 p.2)) := by
  have h : ContDiff ℝ ∞ (fun p : M.IncidenceEdge => (p.1.1,p.1.2,p.2)) := by fun_prop
  exact hf.comp (hg.comp h)

theorem smooth_onEdge {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : M.Point ℝ → F) (hf : ContDiff ℝ ∞ (fun z : M.Index → ℝ => f ⟨z⟩)) :
    ContDiff ℝ ∞ (fun p : M.IncidenceEdge => f (M.cutoffYX p.1.2 p.1.1 p.2)) :=
  M.smooth_edge_composition f hf M.cutoffYX M.smooth_cutoffYX

theorem smooth_edgeSwitch : ContDiff ℝ ∞ M.edgeSwitch := by
  have h : ContDiff ℝ ∞ (fun p : M.IncidenceEdge => p.1.swap) := by
    exact contDiff_fst.snd.prodMk contDiff_fst.fst
  exact h.prodMk (M.smooth_onEdge M.cutoffV M.smooth_cutoffV)

theorem smooth_edgeChart (flip : Bool) :
    ContDiff ℝ ∞ (fun p : M.CutoffVertical × M.EdgeSpace => M.edgeChart flip p.1 p.2) := by
  have h := M.smooth_edgeTranslate.comp
    (contDiff_fst.prodMk ((smooth_edgeAsPi_symm M.verticalIndices).comp contDiff_snd))
  cases flip
  · exact (smooth_edgeAsPi M.verticalIndices).comp h
  · exact (smooth_edgeAsPi M.verticalIndices).comp (M.smooth_edgeSwitch.comp h)

abbrev EdgePiece (d : ℕ) := Fin (2^d) × Fin (2^d)

def edgePiece (k : EdgePiece d) (p : M.CutoffVertical × M.EdgeSpace) : ℝ :=
  let z := M.edgeTranslate p.1 ((edgeAsPi M.verticalIndices).symm p.2)
  M.cutoffPiece (2^d) k.1 k.2 (M.cutoffYX z.1.2 z.1.1 z.2)

theorem smooth_edgePiece [M.AxisLaws] (k : EdgePiece d) :
    ContDiff ℝ ∞ (M.edgePiece k) := by
  have h := M.smooth_edgeTranslate.comp
    (contDiff_fst.prodMk ((smooth_edgeAsPi_symm M.verticalIndices).comp contDiff_snd))
  have hc := (M.cutoffPiece_split (2^d) k.1 k.2).smooth
  exact (M.smooth_onEdge (M.cutoffPiece (2^d) k.1 k.2) hc).comp h

end GradedModel

end NilpotentActions
end

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace NilpotentActions

def edgeEndpoint (a b : ℝ) (upper : Bool) := if upper then b else a

theorem interval_stable {x y a b : ℝ}
    (h : ∀ upper, x < edgeEndpoint a b upper ↔ y < edgeEndpoint a b upper) :
    x ∈ Ico a b ↔ y ∈ Ico a b := by
  have h₀ : x < a ↔ y < a := h false
  have h₁ : x < b ↔ y < b := h true
  simp only [mem_Ico,← not_lt,h₀,h₁]

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) {J B : ℕ}

abbrev EdgeFace := Bool × ((Option M.verticalIndices ⊕ Fin (2^d)) × Bool)

def edgeFaceAxis (b : M.EdgeFace) : M.EdgeAxis :=
  some (b.2.1.elim id (fun _ => none))

def edgeFaceLevel (B : ℕ) (D : M.CellIndex J × M.CellIndex J) (b : M.EdgeFace) : ℝ :=
  let c := if b.1 then D.2 else D.1
  match b.2.1 with
  | .inl none => edgeEndpoint (horizontalKnot J c.1) (horizontalKnot J (c.1.val+1)) b.2.2
  | .inl (some i) =>
    edgeEndpoint (2*B*horizontalKnot J (c.2 i)-B) (2*B*horizontalKnot J ((c.2 i).val+1)-B) b.2.2
  | .inr k => edgeEndpoint (horizontalKnot (2^d) k) (horizontalKnot (2^d) (k.val+1)) b.2.2

def edgeEndpointRow (z : M.EdgeSpace) : M.RealIncidenceRow :=
  (z (some none),fun i => z (some (some i)))

def StableEdge (B : ℕ) (D : M.CellIndex J × M.CellIndex J)
    (a b : Bool → M.EdgeSpace) : Prop :=
  ∀ k : M.EdgeFace, a k.1 (M.edgeFaceAxis k) < M.edgeFaceLevel B D k ↔
    b k.1 (M.edgeFaceAxis k) < M.edgeFaceLevel B D k

theorem stableEdge_cell {D : M.CellIndex J × M.CellIndex J}
    {a b : Bool → M.EdgeSpace} (h : M.StableEdge B D a b) (flip : Bool) :
    M.edgeEndpointRow (a flip) ∈ M.incidenceCell B J (if flip then D.2 else D.1) ↔
    M.edgeEndpointRow (b flip) ∈ M.incidenceCell B J (if flip then D.2 else D.1) := by
  let c := if flip then D.2 else D.1
  have hh : (a flip (some none) ∈ signCell J c.1) ↔ (b flip (some none) ∈ signCell J c.1) :=
    interval_stable fun u => h (flip,.inl none,u)
  have hv (i : M.verticalIndices) :
      a flip (some (some i)) ∈ verticalCellInterval B J (c.2 i) ↔
      b flip (some (some i)) ∈ verticalCellInterval B J (c.2 i) :=
    interval_stable fun u => h (flip,.inl (some i),u)
  exact and_congr hh (forall_congr' fun i => forall_congr' fun _ => hv i)

theorem stableEdge_sign {D : M.CellIndex J × M.CellIndex J}
    {a b : Bool → M.EdgeSpace} (h : M.StableEdge B D a b) (flip : Bool) (k : Fin (2^d)) :
    a flip (some none) ∈ signCell (2^d) k ↔ b flip (some none) ∈ signCell (2^d) k :=
  interval_stable fun u => h (flip,.inr k,u)

variable [M.ProductLaws]
local instance faceIndexFintype : Fintype M.Index := M.finiteIndex

def shiftedEdge (w : M.CutoffVertical) (z : M.EdgeSpace) :=
  M.edgeTranslate w ((edgeAsPi M.verticalIndices).symm z)

def edgeIntegrand (B : ℕ) (D : M.CellIndex J × M.CellIndex J) (p : M.IncidenceEdge) : ℂ :=
  (M.incidenceCell B J D.1).indicator (fun _ => (1:ℂ)) (M.incidenceLeft p) *
    (M.incidenceWeight p : ℂ) *
    (M.incidenceCell B J D.2).indicator (fun _ => (1:ℂ)) (M.incidenceRight p)

theorem edgeIntegrand_apply (B : ℕ) (D : M.CellIndex J × M.CellIndex J) (p : M.IncidenceEdge) :
    M.edgeIntegrand B D p = if M.incidenceLeft p ∈ M.incidenceCell B J D.1 ∧
      M.incidenceRight p ∈ M.incidenceCell B J D.2 then (M.incidenceWeight p : ℂ) else 0 := by
  by_cases h : M.incidenceLeft p ∈ M.incidenceCell B J D.1 <;>
    by_cases h' : M.incidenceRight p ∈ M.incidenceCell B J D.2 <;>
    simp [edgeIntegrand,h,h']

theorem edgeIntegrand_bound {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ x y u, ‖M.incidenceCutoff x y u‖ ≤ A)
    (B : ℕ) (D : M.CellIndex J × M.CellIndex J) (p : M.IncidenceEdge) :
    ‖M.edgeIntegrand B D p‖ ≤ A := by
  rw [edgeIntegrand_apply]
  split
  · rw [Complex.norm_real]
    exact ha _ _ _
  · rwa [norm_zero]

theorem edgeIntegrand_measurable [M.AxisLaws] (B : ℕ) (D : M.CellIndex J × M.CellIndex J) :
    Measurable (M.edgeIntegrand B D) := by
  have he (c : M.CellIndex J) : Measurable ((M.incidenceCell B J c).indicator (fun _ => (1:ℂ))) :=
    measurable_const.indicator (M.incidenceCell_measurable _ _ _)
  exact (((he D.1).comp (M.incidenceLeft_preserves B).measurable).mul
    (Complex.measurable_ofReal.comp M.incidenceWeight_measurable)).mul
    ((he D.2).comp (M.incidenceRight_preserves B).measurable)

def shiftedIntegrand (B : ℕ) (D : M.CellIndex J × M.CellIndex J) (w : M.CutoffVertical) :=
  M.edgeIntegrand B D ∘ M.shiftedEdge w

theorem shiftedEdge_volume (w : M.CutoffVertical) : MeasurePreserving (M.shiftedEdge w) :=
  (M.edgeTranslate_volume w).comp (edgeAsPi_volume M.verticalIndices).symm

theorem shiftedIntegrand_integral (B : ℕ) (D : M.CellIndex J × M.CellIndex J)
    (w : M.CutoffVertical) :
    (∫ z, M.shiftedIntegrand B D w z) = ∫ p, M.edgeIntegrand B D p := by
  refine (M.shiftedEdge_volume w).integral_comp ?_ _
  let e : M.EdgeSpace ≃ᵐ M.IncidenceEdge :=
    { toFun := M.shiftedEdge w
      invFun := fun p => edgeAsPi M.verticalIndices (M.edgeTranslate (-w) p)
      left_inv := by intro z; simp [shiftedEdge,M.edgeTranslate_cancel]
      right_inv := by
        intro p
        simp only [shiftedEdge,MeasurableEquiv.symm_apply_apply]
        simpa using M.edgeTranslate_cancel (-w) p
      measurable_toFun := (M.shiftedEdge_volume w).measurable
      measurable_invFun := (edgeAsPi M.verticalIndices).measurable.comp
        (M.edgeTranslate_volume (-w)).measurable }
  exact e.measurableEmbedding

set_option maxHeartbeats 700000 in
theorem shiftedIntegrand_stable {w : M.CutoffVertical} {x y : M.EdgeSpace}
    {D : M.CellIndex J × M.CellIndex J} {L : ℝ} (hL : 0 ≤ L)
    (hp : ∀ k, ‖M.edgePiece k (w,x)-M.edgePiece k (w,y)‖ ≤ L * ‖x-y‖)
    (h : M.StableEdge B D (fun b => M.edgeChart b w x) (fun b => M.edgeChart b w y)) :
    ‖M.shiftedIntegrand B D w x-M.shiftedIntegrand B D w y‖ ≤ L * ‖x-y‖ := by
  let p := M.shiftedEdge w x
  let q := M.shiftedEdge w y
  have hx : M.incidenceLeft p ∈ M.incidenceCell B J D.1 ↔
      M.incidenceLeft q ∈ M.incidenceCell B J D.1 := M.stableEdge_cell h false
  have hy : M.incidenceRight p ∈ M.incidenceCell B J D.2 ↔
      M.incidenceRight q ∈ M.incidenceCell B J D.2 := M.stableEdge_cell h true
  change ‖M.edgeIntegrand B D p-M.edgeIntegrand B D q‖ ≤ _
  rw [edgeIntegrand_apply,edgeIntegrand_apply,← hx,← hy]
  split
  next hm =>
    obtain ⟨hi,hxi⟩ := signCellIndex_mem (by positivity : 0 < (2:ℕ)^d)
      (signCell_subset D.1.1.isLt hm.1.1)
    obtain ⟨hj,hyj⟩ := signCellIndex_mem (by positivity : 0 < (2:ℕ)^d)
      (signCell_subset D.2.1.isLt hm.2.1)
    let i : Fin (2^d) := ⟨_,hi⟩
    let j : Fin (2^d) := ⟨_,hj⟩
    have hx' : q.1.2 ∈ signCell (2^d) i := (M.stableEdge_sign h false i).mp hxi
    have hy' : q.1.1 ∈ signCell (2^d) j := (M.stableEdge_sign h true j).mp hyj
    have hp₁ : p.1.2 ∈ signCell (2^d) i := hxi
    have hp₂ : p.1.1 ∈ signCell (2^d) j := hyj
    rw [← Complex.ofReal_sub,Complex.norm_real,incidenceWeight,incidenceWeight,
      M.incidenceCutoff_cell i.isLt j.isLt hp₁ hp₂,
      M.incidenceCutoff_cell i.isLt j.isLt hx' hy']
    exact hp (i,j)
  next =>
    rw [sub_zero,norm_zero]
    exact mul_nonneg hL (norm_nonneg _)

end GradedModel

end NilpotentActions
end

noncomputable section
open MeasureTheory
open scoped Classical
namespace NilpotentActions

theorem norm_of_originBox {ι : Type*} [Fintype ι] {B : ℝ} {x : ι → ℝ}
    (hB : 0 ≤ B) (hx : x ∈ originBox B) : ‖x‖ ≤ B := by
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  exact fun i => abs_le.mpr (hx i (Set.mem_univ _))

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
local instance edgeMeshIndexFintype : Fintype M.Index := M.finiteIndex

theorem edgeIntegrand_support {J B : ℕ} (D : M.CellIndex J × M.CellIndex J)
    {p : M.IncidenceEdge} (hp : M.edgeIntegrand B D p ≠ 0) :
    ‖edgeAsPi M.verticalIndices p‖ ≤ 2 := by
  have h : M.incidenceCutoff p.1.2 p.1.1 p.2 ≠ 0 := by
    intro hz
    exact hp (by simp [edgeIntegrand,incidenceWeight,hz])
  obtain ⟨hx,hy,hu⟩ := M.incidenceCutoff_support h
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
  rintro (_|(_|i))
  · rw [edgeAsPi_none,Real.norm_of_nonneg hy.1]
    exact hy.2.le.trans (by norm_num)
  · rw [edgeAsPi_horizontal,Real.norm_of_nonneg hx.1]
    exact hx.2.le.trans (by norm_num)
  · rw [edgeAsPi_vertical]
    exact (norm_le_pi_norm _ i).trans hu

theorem shiftedIntegrand_radius :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : M.CutoffVertical, ‖w‖ ≤ 1 →
      ∀ J b : ℕ, ∀ D : M.CellIndex J × M.CellIndex J,
      Function.support (M.shiftedIntegrand b D w) ⊆ originBox B := by
  obtain ⟨B,hB,h⟩ := smooth_mesh_bounds
    (fun f p => M.edgeChart f p.1 p.2) M.smooth_edgeChart 2
  refine ⟨B,hB,?_⟩
  intro w hw J b D x hx i _
  have ht : ‖M.edgeChart false w x‖ ≤ 2 := M.edgeIntegrand_support D hx
  have hu := (h false (-w) (by rwa [norm_neg]) _ ht).1
  rw [M.edgeChart_cancel] at hu
  exact abs_le.mp ((norm_le_pi_norm _ i).trans hu)

set_option maxHeartbeats 1100000 in
theorem shiftedIntegrand_mesh [M.AxisLaws] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : M.CutoffVertical, ‖w‖ ≤ 1 →
      ∀ J b : ℕ, ∀ D : M.CellIndex J × M.CellIndex J, ∀ h u : M.EdgeSpace,
      (∀ j, 0 < h j) → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → (∀ j, h j ≤ ε) →
      Summable (fun m => M.shiftedIntegrand b D w (meshNode h u m)) ∧
      ‖(∏ j, (h j : ℂ))*(∑' m, M.shiftedIntegrand b D w (meshNode h u m)) -
        (∫ p, M.edgeIntegrand b D p)‖ ≤ C * ε := by
  obtain ⟨B,hB,hS⟩ := M.shiftedIntegrand_radius
  obtain ⟨R,hR,hT⟩ := smooth_mesh_bounds
    (fun f p => M.edgeChart f p.1 p.2) M.smooth_edgeChart (B+1)
  obtain ⟨K,hK,hP⟩ := smooth_mesh_bounds M.edgePiece M.smooth_edgePiece (B+1)
  obtain ⟨A,hA,hW⟩ := M.incidenceCutoff_bounded
  let L := max R K
  have hL : 0 ≤ L := hR.trans (le_max_left _ _)
  refine ⟨meshFaceConstant M.EdgeAxis M.EdgeFace B R L A,by unfold meshFaceConstant; positivity,?_⟩
  intro w hw J b D h u hh ε hε₀ hε hwidth
  have hs := hS w hw J b D
  have hz (m) (hm : m ∉ meshIndices h u B) :
      M.shiftedIntegrand b D w (meshNode h u m) = 0 := by
    by_contra hn
    apply hm
    refine (mem_meshIndices hh).mpr fun i => ?_
    have hi := hs hn i (Set.mem_univ _)
    exact ⟨by linarith [hi.1],hi.2⟩
  refine ⟨summable_of_ne_finset_zero hz,?_⟩
  rw [tsum_eq_sum hz,norm_sub_rev,← M.shiftedIntegrand_integral b D w]
  let T (k : M.EdgeFace) := M.edgeChart k.1 w
  have hb (x : M.EdgeSpace) (hx : x ∈ originBox (B+1)) :=
    norm_of_originBox (by positivity : 0 ≤ B+1) hx
  apply meshError_faces (T := T) (fun k => M.edgeChart_volume _ _) M.edgeFaceAxis
    (M.edgeFaceLevel b D) hB hR hL hA _ _ _ hs _ _ h u hh hε₀ hε hwidth
  · exact fun k x hx => (hT k.1 w hw x (hb x hx)).1
  · exact fun k x hx y hy => ((hT k.1 w hw x (hb x hx)).2 y (hb y hy)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (M.edgeIntegrand_measurable b D).comp (M.shiftedEdge_volume w).measurable
  · exact fun x => M.edgeIntegrand_bound hA hW b D (M.shiftedEdge w x)
  · intro x hx y hy hxy
    apply M.shiftedIntegrand_stable hL _ hxy
    exact fun k => ((hP k w hw x (hb x hx)).2 y (hb y hy)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d)
local instance residueIndexFintype : Fintype M.Index := M.finiteIndex

def edgeWeight : M.EdgeAxis → ℕ
  | none => 1
  | some none => 1
  | some (some i) => M.weight i.val

theorem edgeWeight_pos (i : M.EdgeAxis) : 0 < M.edgeWeight i := by
  rcases i with _|(_|i)
  · exact Nat.one_pos
  · exact Nat.one_pos
  · exact M.positive i.val

theorem edgeWeight_sum [M.ProductLaws] : ∑ i, M.edgeWeight i = M.homogeneousDimension := by
  have hq : 2 ≤ M.homogeneousDimension := by
    have h := sum_le_sum_of_subset_of_nonneg (subset_univ ({M.xIndex,M.yIndex} : Finset M.Index))
      (f := M.weight) (fun _ _ _ => Nat.zero_le _)
    simpa [M.distinct,M.xWeight,M.yWeight,homogeneousDimension] using h
  have ht := M.sum_weight_verticalIndices
  rw [show Fintype.ofFinite M.verticalIndices = (inferInstance : Fintype M.verticalIndices) from
    Subsingleton.elim _ _] at ht
  rw [Fintype.sum_option,Fintype.sum_option]
  simp only [edgeWeight,ht]
  omega

theorem edgeAxis_card :
    Fintype.card M.EdgeAxis = Fintype.card M.verticalIndices + 2 := by
  simp [EdgeAxis]

def edgeWidth (t h : ℕ) (i : M.EdgeAxis) := (h:ℝ)/(t:ℝ)^M.edgeWeight i

def edgeOffset {h : ℕ} (t : ℕ) (a : M.EdgeAxis → ZMod h) (i : M.EdgeAxis) :=
  ((a i).val:ℝ)/(t:ℝ)^M.edgeWeight i

def edgeResidueNode {h : ℕ} (a : M.EdgeAxis → ZMod h) (m : M.EdgeAxis → ℤ) (i : M.EdgeAxis) : ℤ :=
  (a i).val + (h:ℤ)*m i

theorem edgeResidueNode_cast {h : ℕ} [NeZero h] (a : M.EdgeAxis → ZMod h)
    (m : M.EdgeAxis → ℤ) : (fun i => (M.edgeResidueNode a m i : ZMod h)) = a := by
  funext i
  simp [edgeResidueNode]

def edgeNormalize (t : ℕ) (z : M.EdgeAxis → ℤ) (i : M.EdgeAxis) : ℝ :=
  (z i : ℝ)/(t:ℝ)^M.edgeWeight i

theorem edgeNormalize_node {h : ℕ} (t : ℕ) (a : M.EdgeAxis → ZMod h)
    (m : M.EdgeAxis → ℤ) :
    meshNode (M.edgeWidth t h) (M.edgeOffset t a) m =
      M.edgeNormalize t (M.edgeResidueNode a m) := by
  funext i
  simp only [meshNode,edgeWidth,edgeOffset,edgeNormalize,edgeResidueNode]
  push_cast
  ring

theorem edgeWidth_prod [M.ProductLaws] (t h : ℕ) :
    (∏ i, (M.edgeWidth t h i : ℂ)) =
      (h:ℂ)^(Fintype.card M.verticalIndices+2)/(t:ℂ)^M.homogeneousDimension := by
  simp only [edgeWidth,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    prod_div_distrib,prod_const,card_univ,prod_pow_eq_pow_sum,M.edgeWeight_sum,M.edgeAxis_card]

variable [M.ProductLaws]


def normalizedRightShift (t : ℕ) (ρ : M.Vertical (R := ℝ)) : M.CutoffVertical :=
  M.verticalRealCoordinates.symm (M.verticalDilation (t:ℝ)⁻¹ ρ⁻¹)

theorem normalizedRightShift_le {t : ℕ} (ht : 1 ≤ t) (ρ : M.Vertical (R := ℝ))
    (hρ : ∀ i, ρ.val.coord i ∈ Set.Ico (0:ℝ) 1) :
    ‖M.normalizedRightShift t ρ‖ ≤ 1 := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h₁ := M.scaledVerticalCube_bound ht' ρ hρ
  have h₂ : (t:ℝ)⁻¹^2 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht')
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  exact (norm_le_pi_norm _ i.val).trans (h₁.trans h₂)

/-- The normalized residue grid uses the right translate of the common
vertical coordinate before dilation. -/
theorem shiftedEdge_lattice (t : ℕ) (ρ : M.Vertical (R := ℝ)) (z : M.EdgeAxis → ℤ)
    (m : M.Vertical (R := ℤ)) (hm : ∀ i : M.verticalIndices, m.val.coord i.val = z (some (some i))) :
    let p := M.shiftedEdge (M.normalizedRightShift t ρ) (M.edgeNormalize t z)
    p.1 = ((z none:ℝ)/t,(z (some none):ℝ)/t) ∧
      (M.verticalRealCoordinates p.2).val =
        M.dilate (t:ℝ)⁻¹ (M.latticeReal m.val*ρ.val⁻¹) := by
  let v := M.verticalCoefficientHom (Int.castRingHom ℝ) m
  have hV : ((edgeAsPi M.verticalIndices).symm (M.edgeNormalize t z)).2 =
      M.verticalRealCoordinates.symm (M.verticalDilation (t:ℝ)⁻¹ v) := by
    rw [edgeAsPi_symm_apply]
    funext i
    change (z (some (some i)):ℝ)/(t:ℝ)^M.weight i.val =
      (t:ℝ)⁻¹^M.weight i.val*(m.val.coord i.val:ℝ)
    rw [hm,inv_pow,div_eq_mul_inv,mul_comm]
  constructor
  · change ((edgeAsPi M.verticalIndices).symm (M.edgeNormalize t z)).1 = _
    simp [edgeAsPi_symm_apply,edgeNormalize,edgeWeight]
  · simp only [shiftedEdge,edgeTranslate,hV,normalizedRightShift,Equiv.apply_symm_apply]
    exact ((M.dilationHom (t:ℝ)⁻¹).map_mul (M.latticeReal m.val) ρ.val⁻¹).symm

/-- One residue class, with a uniform constant for both individual cells,
all mesh offsets and all vertical right translations of norm at most one. -/
theorem edge_residue_integral [M.AxisLaws] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : M.CutoffVertical, ‖w‖ ≤ 1 →
      ∀ J b : ℕ, ∀ D : M.CellIndex J × M.CellIndex J,
      ∀ t h : ℕ, 1 ≤ h → h ≤ t → ∀ a : M.EdgeAxis → ZMod h,
      let f := fun m => M.shiftedIntegrand b D w (M.edgeNormalize t (M.edgeResidueNode a m))
      Summable f ∧
      ‖(h:ℂ)^(Fintype.card M.verticalIndices+2)/(t:ℂ)^M.homogeneousDimension * (∑' m, f m) -
        (∫ p, M.edgeIntegrand b D p)‖ ≤ C * ((h:ℝ)/t) := by
  obtain ⟨C,hC,h⟩ := M.shiftedIntegrand_mesh
  refine ⟨C,hC,?_⟩
  intro w hw J b D t q hq hqt a
  have hq₀ : 0 < q := hq
  have ht₁ : (1:ℝ) ≤ t := by exact_mod_cast hq.trans hqt
  have ht₀ : (0:ℝ) < t := zero_lt_one.trans_le ht₁
  have hlo (i) : 0 < M.edgeWidth t q i := by unfold edgeWidth; positivity
  have hhi (i) : M.edgeWidth t q i ≤ (q:ℝ)/t :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht₀ (le_self_pow₀ ht₁ (M.edgeWeight_pos i).ne')
  have he := h w hw J b D _ (M.edgeOffset t a) hlo ((q:ℝ)/t) (by positivity)
    ((div_le_one ht₀).mpr (by exact_mod_cast hqt)) hhi
  simpa only [M.edgeNormalize_node,M.edgeWidth_prod] using he

end GradedModel

end NilpotentActions
end

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal InnerProductSpace
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {B J Q : ℕ}
local instance entryIndexFintype : Fintype M.Index := M.finiteIndex

theorem cellMatrix_volume (hB : M.IsIncidenceRadius B) (D : M.CellIndex J × M.CellIndex J) :
    M.cellMatrix B J D.1 D.2 =
      (Fintype.card (M.CellIndex J) : ℂ) * (volume.real (M.incidenceCube B) : ℂ)⁻¹ *
        (∫ p, M.edgeIntegrand B D p) := by
  let S : Set M.IncidenceEdge :=
    (Set.Ico (0:ℝ) 1 ×ˢ Set.Ico (0:ℝ) 1) ×ˢ Set.univ
  have hEdges : M.incidenceEdges B =
      (volume (M.incidenceCube B))⁻¹ • (volume.restrict S) := by
    unfold incidenceEdges incidenceHorizontal incidenceVertical
    rw [Measure.prod_smul_right,Measure.prod_restrict,Measure.restrict_prod_eq_prod_univ]
    rfl
  have hI : (∫ p in S, M.edgeIntegrand B D p) = ∫ p, M.edgeIntegrand B D p := by
    conv_rhs => rw [← setIntegral_univ]
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (Set.subset_univ S)
    intro p hp
    rw [edgeIntegrand_apply]
    split
    · next h =>
      exact False.elim (hp.2 ⟨⟨signCell_subset D.2.1.isLt h.2.1,
        signCell_subset D.1.1.isLt h.1.1⟩,Set.mem_univ _⟩)
    · rfl
  rw [M.cellMatrix_entry hB]
  change (Fintype.card (M.CellIndex J) : ℂ) * (∫ p, M.edgeIntegrand B D p ∂M.incidenceEdges B) = _
  rw [hEdges,integral_smul_measure,Complex.real_smul,ENNReal.toReal_inv,
    Complex.ofReal_inv,hI,mul_assoc]
  rfl

attribute [local instance high] rowDecidableEq rowVerticalDecidableEq

def edgePhase {h : ℕ} [NeZero h] (a b : Option M.verticalIndices → ZMod h)
    (z : M.EdgeAxis → ZMod h) : ℂ :=
  let x := z (some none)
  let y := z none
  let u := fun i => z (some (some i))
  star (finiteCoordinateCharacter a (residueRow x u)) *
    finiteCoordinateCharacter b (residueRow y (M.residueShift x y u))

theorem edgePhase_norm {h : ℕ} [NeZero h] (a b : Option M.verticalIndices → ZMod h)
    (z : M.EdgeAxis → ZMod h) :
    ‖M.edgePhase a b z‖ = 1 := by
  simp [edgePhase,finiteCoordinateCharacter,norm_prod,
    ZMod.stdAddChar_apply,Circle.norm_coe]

theorem incidenceFourierEntry_edgePhase {h : ℕ} [NeZero h]
    (a b : Option M.verticalIndices → ZMod h) :
    M.incidenceFourierEntry a b =
      ((h:ℂ)^(Fintype.card M.verticalIndices+2))⁻¹ * ∑ z, M.edgePhase a b z := by
  rw [M.incidenceFourierEntry_formula]
  have he : (Fintype.card (Option M.verticalIndices → ZMod h) : ℂ)⁻¹ * (h:ℂ)⁻¹ =
      ((h:ℂ)^(Fintype.card M.verticalIndices+2))⁻¹ := by
    rw [← mul_inv,Fintype.card_fun,Fintype.card_option,ZMod.card,Nat.cast_pow,
      pow_succ (h:ℂ) (Fintype.card M.verticalIndices+1)]
  rw [he]
  apply congrArg (((h:ℂ)^(Fintype.card M.verticalIndices+2))⁻¹ * ·)
  have hs (z : ZMod h) :
      (∑ u, M.edgePhase a b (residueRow z u)) =
        ∑ x, ∑ u, M.edgePhase a b (residueRow z (residueRow x u)) := residueRow_sum _
  rw [residueRow_sum]
  simp_rw [hs]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm

end GradedModel

end NilpotentActions
end

noncomputable section
open MeasureTheory Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

section Uniform

variable {I : Type*} [Fintype I]

theorem average_phase_error [Nonempty I] (φ f : I → ℂ) (a : ℂ) {δ : ℝ}
    (hp : ∀ i, ‖φ i‖ = 1) (hf : ∀ i, ‖f i - a‖ ≤ δ) :
    ‖(Fintype.card I:ℂ)⁻¹ * (∑ i, φ i * f i) - (Fintype.card I:ℂ)⁻¹ * (∑ i, φ i) * a‖ ≤ δ := by
  rw [mul_assoc,← mul_sub,sum_mul,← sum_sub_distrib,norm_mul,norm_inv,Complex.norm_natCast]
  have h : ‖∑ i, (φ i * f i - φ i * a)‖ ≤ ∑ _i : I, δ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← mul_sub,norm_mul,hp,one_mul]
    exact hf i
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

theorem coordinate_entry_norm [DecidableEq I]
    (T : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i j : I, ‖T (EuclideanSpace.single j 1) i‖ ≤ δ) :
    ‖T‖ ≤ Fintype.card I * δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv : v = ∑ j, v j • EuclideanSpace.single j 1 := by
    ext i
    simp [WithLp.ofLp_sum,Finset.sum_apply,Pi.single_apply]
  have hs (i : I) : ‖T v i‖^2 ≤ δ^2 * ((Fintype.card I : ℝ) * ∑ j, ‖v j‖^2) := by
    have h₁ : ‖T v i‖ ≤ δ * ∑ j, ‖v j‖ := by
      conv_lhs => rw [hv,map_sum,WithLp.ofLp_sum,Finset.sum_apply]
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [map_smul,PiLp.smul_apply,norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_right (h i j) (norm_nonneg _)
    have h₂ := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1 : ℝ)) (fun j => ‖v j‖)
    simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h₂
    refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  refine (sum_le_sum fun i _ => hs i).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

end Uniform

end NilpotentActions
end

noncomputable section
open MeasureTheory Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) {h Q J B : ℕ}
local instance nodeIndexFintype : Fintype M.Index := M.finiteIndex

abbrev LatticeEdge := M.EdgeAxis → ℤ
abbrev LatticeRow := Option M.verticalIndices → ℤ

def edgeClasses (h : ℕ) [NeZero h] :
    ((M.EdgeAxis → ZMod h) × M.LatticeEdge) ≃ M.LatticeEdge where
  toFun p := M.edgeResidueNode p.1 p.2
  invFun z := (fun i => (z i : ZMod h),fun i => z i/(h:ℤ))
  right_inv z := by
    funext i
    change ((z i : ZMod h).val : ℤ) + (h:ℤ) * (z i/(h:ℤ)) = z i
    rw [ZMod.val_intCast,Int.emod_add_mul_ediv]
  left_inv := by
    rintro ⟨a,m⟩
    apply Prod.ext
    · exact M.edgeResidueNode_cast a m
    · funext i
      change ((a i).val + (h:ℤ)*m i)/(h:ℤ) = m i
      have ha : ((a i).val : ℤ) < h := by exact_mod_cast (a i).val_lt
      rw [mul_comm,Int.add_mul_ediv_right _ _ (by exact_mod_cast NeZero.ne h),
        Int.ediv_eq_zero_of_lt (by positivity) ha,zero_add]

def edgeTail (z : M.LatticeEdge) : M.LatticeRow := fun i => z (some i)

variable [M.ProductLaws]

def edgeHead (z : M.LatticeEdge) : M.LatticeRow :=
  M.latticeRowSplit.symm (z none,M.verticalShift (z (some none),z none)
    (M.latticeRowSplit (M.edgeTail z)).2)

omit [M.ProductLaws] in
theorem edgeTail_cast (h : ℕ) (z : M.LatticeEdge) :
    cellResidue M.edgeTail h z = residueRow (z (some none) : ZMod h)
      (fun i => (z (some (some i)) : ZMod h)) := by
  funext i
  cases i <;> rfl

theorem edgeHead_cast (h : ℕ) (z : M.LatticeEdge) :
    cellResidue M.edgeHead h z = residueRow (z none : ZMod h)
      (M.residueShift (z (some none):ZMod h) (z none)
        (fun i => (z (some (some i)) : ZMod h))) := by
  apply (M.residueRowSplit h).injective
  let φ := Int.castRingHom (ZMod h)
  let u := M.edgeTail z
  have hu := congrArg Prod.snd (M.residueRowSplit_cast h u)
  change M.residueVerticalCoordinates h (fun i => (z (some (some i)) : ZMod h)) =
    M.verticalCoefficientHom φ (M.latticeRowSplit u).2 at hu
  change M.residueRowSplit h (fun i => (M.edgeHead z i : ZMod h)) = _
  rw [M.residueRowSplit_cast,edgeHead,Equiv.apply_symm_apply,M.verticalShift_natural]
  change ((z none:ZMod h),M.verticalShift ((z (some none) : ZMod h),(z none : ZMod h)) (M.verticalCoefficientHom φ (M.latticeRowSplit u).2)) =
    ((z none:ZMod h),M.residueVerticalCoordinates h ((M.residueVerticalCoordinates h).symm
      (M.verticalShift ((z (some none) : ZMod h),(z none : ZMod h)) (M.residueVerticalCoordinates h (fun i => (z (some (some i)) : ZMod h))))))
  rw [Equiv.apply_symm_apply,hu]

attribute [local instance high] rowDecidableEq

def edgeCharacter (a b : M.IncidenceLabel Q) (z : M.LatticeEdge) : ℂ :=
  star (retainedCharacter M.edgeTail a z) * retainedCharacter M.edgeHead b z

theorem edgeCharacter_reduce [NeZero h] (a b : M.IncidenceLabel Q)
    (ha : a.1.val+1 ∣ h) (hb : b.1.val+1 ∣ h) (z : M.LatticeEdge) :
    M.edgeCharacter a b z = M.edgePhase (retainedFrequency h a) (retainedFrequency h b)
      (fun i => (z i : ZMod h)) := by
  unfold edgeCharacter retainedCharacter
  rw [← cellCharacter_reduce M.edgeTail ha,← cellCharacter_reduce M.edgeHead hb,
    M.edgeTail_cast,M.edgeHead_cast]
  rfl

end GradedModel

end NilpotentActions
end

noncomputable section
open MeasureTheory Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {h Q J B t : ℕ}
local instance phaseIndexFintype : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

def edgeTest (t B : ℕ) (D : M.CellIndex J × M.CellIndex J)
    (w : M.CutoffVertical) (z : M.LatticeEdge) : ℂ :=
  M.shiftedIntegrand B D w (M.edgeNormalize t z)

/-- A common finite truncation works for every pair of cells. -/
theorem edgeTest_support (ht : 0 < t) {w : M.CutoffVertical} (hw : ‖w‖ ≤ 1) :
    ∃ S : Finset M.LatticeEdge, ∀ z, z ∉ S → ∀ J B : ℕ, ∀ D : M.CellIndex J × M.CellIndex J,
      M.edgeTest t B D w z = 0 := by
  obtain ⟨R,hR,h⟩ := M.shiftedIntegrand_radius
  let l := M.edgeWidth t 1
  refine ⟨meshIndices l 0 R,?_⟩
  intro z hz j b D
  by_contra hne
  have hs := h w hw j b D (show M.edgeNormalize t z ∈
    Function.support (M.shiftedIntegrand b D w) from hne)
  apply hz
  rw [mem_meshIndices (by intro i; unfold l edgeWidth; positivity : ∀ i, 0 < l i)]
  intro i
  have hi := hs i (Set.mem_univ _)
  have he : meshNode l 0 z i = M.edgeNormalize t z i := by
    simp only [meshNode,l,edgeWidth,edgeNormalize,Pi.zero_apply,Nat.cast_one]
    ring
  rw [he]
  exact ⟨by linarith [hi.1],hi.2⟩

def edgeFourierSum (t B : ℕ) (D : M.CellIndex J × M.CellIndex J) (w : M.CutoffVertical)
    (a b : M.IncidenceLabel Q) : ℂ :=
  ((t:ℂ)^M.homogeneousDimension)⁻¹ *
    ∑' z, M.edgeCharacter a b z * M.edgeTest t B D w z

def classIntegral (t B : ℕ) (D : M.CellIndex J × M.CellIndex J)
    (w : M.CutoffVertical) (z : M.EdgeAxis → ZMod h) :=
  (h:ℂ)^(Fintype.card M.verticalIndices+2)/(t:ℂ)^M.homogeneousDimension *
    ∑' m, M.edgeTest t B D w (M.edgeResidueNode z m)

omit [M.ProductLaws] in
theorem edgeClass_card (h : ℕ) [NeZero h] :
    (Fintype.card (M.EdgeAxis → ZMod h) : ℂ) =
      (h:ℂ)^(Fintype.card M.verticalIndices+2) := by
  rw [Fintype.card_fun,ZMod.card,Nat.cast_pow,M.edgeAxis_card]

theorem edgeFourierSum_classes [NeZero h] (ht : 0 < t)
    (D : M.CellIndex J × M.CellIndex J) {w : M.CutoffVertical} (hw : ‖w‖ ≤ 1)
    (a b : M.IncidenceLabel Q) (ha : a.1.val+1 ∣ h) (hb : b.1.val+1 ∣ h) :
    M.edgeFourierSum t B D w a b =
      (Fintype.card (M.EdgeAxis → ZMod h) : ℂ)⁻¹ *
        ∑ z, M.edgePhase (retainedFrequency h a) (retainedFrequency h b) z *
          M.classIntegral t B D w z := by
  let f (z : M.LatticeEdge) := M.edgeCharacter a b z * M.edgeTest t B D w z
  obtain ⟨S,hS⟩ := M.edgeTest_support ht hw
  have hf : Summable f :=
    summable_of_ne_finset_zero (s := S) fun z hz => mul_eq_zero_of_right _ (hS z hz J B D)
  have he : Summable (fun p => f (M.edgeClasses h p)) := (M.edgeClasses h).summable_iff.mpr hf
  unfold edgeFourierSum
  rw [← (M.edgeClasses h).tsum_eq f,he.tsum_prod,tsum_fintype,mul_sum,mul_sum,M.edgeClass_card]
  refine sum_congr rfl fun z _ => ?_
  have hs (m) : f (M.edgeClasses h (z,m)) =
      M.edgePhase (retainedFrequency h a) (retainedFrequency h b) z *
        M.edgeTest t B D w (M.edgeResidueNode z m) := by
    change M.edgeCharacter a b (M.edgeResidueNode z m) * _ = _
    rw [M.edgeCharacter_reduce a b ha hb,M.edgeResidueNode_cast]
    <;> rfl
  simp only [hs,tsum_mul_left,classIntegral]
  have hn : (h:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne h
  field_simp <;> ring

variable [M.AxisLaws]

theorem edgeFourierSum_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t h : ℕ} [NeZero h], h ≤ t →
      ∀ w : M.CutoffVertical, ‖w‖ ≤ 1 → ∀ J B Q : ℕ, ∀ D : M.CellIndex J × M.CellIndex J,
      ∀ a b : M.IncidenceLabel Q, a.1.val+1 ∣ h → b.1.val+1 ∣ h →
      ‖M.edgeFourierSum t B D w a b -
        M.incidenceFourierEntry (retainedFrequency h a) (retainedFrequency h b) *
          (∫ p, M.edgeIntegrand B D p)‖ ≤ C * ((h:ℝ)/t) := by
  obtain ⟨C,hC,hK⟩ := M.edge_residue_integral
  refine ⟨C,hC,?_⟩
  intro t r _ hrt w hw j b q D a c ha hc
  have hr := NeZero.pos r
  rw [M.edgeFourierSum_classes (hr.trans_le hrt) D hw a c ha hc,
    M.incidenceFourierEntry_edgePhase,← M.edgeClass_card]
  exact average_phase_error _ _ _ (M.edgePhase_norm _ _) fun z => (hK w hw j b D t r hr hrt z).2

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {t B J Q N : ℕ}
local instance pairIndexFintype : Fintype M.Index := M.finiteIndex

def packEdge (r : M.IncidenceRow) (y : ℤ) : M.LatticeEdge :=
  fun i => Option.casesOn i y (M.latticeRowSplit.symm r)

def leftEndpoint (z : M.LatticeEdge) : M.IncidenceRow :=
  M.latticeRowSplit (M.edgeTail z)

def rightEndpoint (z : M.LatticeEdge) : M.IncidenceRow :=
  M.latticeRowSplit (M.edgeHead z)

theorem packEdge_left (r : M.IncidenceRow) (y : ℤ) :
    M.leftEndpoint (M.packEdge r y) = r := M.latticeRowSplit.apply_symm_apply r

theorem packEdge_right (r : M.IncidenceRow) (y : ℤ) :
    M.rightEndpoint (M.packEdge r y) = (y,M.verticalShift (r.1,y) r.2) := by
  rw [rightEndpoint,edgeHead,Equiv.apply_symm_apply]
  change (y,M.verticalShift ((M.leftEndpoint (M.packEdge r y)).1,y)
    (M.leftEndpoint (M.packEdge r y)).2) = _
  rw [M.packEdge_left]

theorem packEdge_endpoints (z : M.LatticeEdge) :
    M.packEdge (M.leftEndpoint z) (M.rightEndpoint z).1 = z := by
  have hy : (M.rightEndpoint z).1 = z none := by
    rw [rightEndpoint,edgeHead,Equiv.apply_symm_apply]
  rw [hy]
  funext i
  cases i with
  | none => rfl
  | some i =>
    exact congrFun (M.latticeRowSplit.symm_apply_apply (M.edgeTail z)) i

theorem endpoints_incident (z : M.LatticeEdge) :
    M.verticalShift ((M.leftEndpoint z).1,(M.rightEndpoint z).1) (M.leftEndpoint z).2 =
      (M.rightEndpoint z).2 := by
  have he := M.packEdge_right (M.leftEndpoint z) (M.rightEndpoint z).1
  rw [M.packEdge_endpoints] at he
  exact congrArg Prod.snd he.symm

def edgePoint (t : ℕ) (w : M.CutoffVertical) (z : M.LatticeEdge) :=
  M.shiftedEdge w (M.edgeNormalize t z)

def sampleWeight (t : ℕ) (w : M.CutoffVertical) (z : M.LatticeEdge) :=
  M.incidenceWeight (M.edgePoint t w z)

def weightedWindow (t : ℕ) (w : M.CutoffVertical) (W V : Finset M.IncidenceRow) :=
  windowKernel fun (r : W) (s : V) =>
    if M.verticalShift (r.val.1,s.val.1) r.val.2 = s.val.2 then
      (t:ℂ)⁻¹ * (M.sampleWeight t w (M.packEdge r.val s.val.1) : ℂ) else 0

variable {W V : Finset M.IncidenceRow} {w : M.CutoffVertical}

def edgePairs (W V : Finset M.IncidenceRow) : Finset (W × V) :=
  univ.filter fun p =>
    M.verticalShift (p.1.val.1,p.2.val.1) p.1.val.2 = p.2.val.2

theorem edgePairs_ends {r : W} {s : V} (h : (r,s) ∈ M.edgePairs W V) :
    M.leftEndpoint (M.packEdge r.val s.val.1) = r.val ∧
    M.rightEndpoint (M.packEdge r.val s.val.1) = s.val := by
  have hs : M.verticalShift (r.val.1,s.val.1) r.val.2 = s.val.2 := (mem_filter.mp h).2
  rw [M.packEdge_left,M.packEdge_right,hs]
  exact ⟨rfl,rfl⟩

theorem edgePairs_sum (W V : Finset M.IncidenceRow) (F : M.LatticeEdge → ℂ)
    (hf : ∀ z, F z ≠ 0 → M.leftEndpoint z ∈ W ∧ M.rightEndpoint z ∈ V) :
    (∑' z, F z) = ∑ p ∈ M.edgePairs W V, F (M.packEdge p.1.val p.2.val.1) := by
  let f (p : W × V) := M.packEdge p.1.val p.2.val.1
  have hi : Set.InjOn f (M.edgePairs W V) := by
    rintro ⟨r,s⟩ h ⟨r',s'⟩ h' he
    obtain ⟨hr,hs⟩ := M.edgePairs_ends h
    obtain ⟨hr',hs'⟩ := M.edgePairs_ends h'
    exact Prod.ext (Subtype.ext (hr.symm.trans ((congrArg M.leftEndpoint he).trans hr')))
      (Subtype.ext (hs.symm.trans ((congrArg M.rightEndpoint he).trans hs')))
  rw [tsum_eq_sum (s := (M.edgePairs W V).image f),sum_image hi]
  intro z hz
  by_contra hn
  obtain ⟨hr,hs⟩ := hf z hn
  exact hz (mem_image.mpr ⟨(⟨_,hr⟩,⟨_,hs⟩),mem_filter.mpr ⟨mem_univ _,M.endpoints_incident z⟩,
    M.packEdge_endpoints z⟩)

theorem weightedWindow_inner (W V : Finset M.IncidenceRow) (t : ℕ) (w : M.CutoffVertical)
    (f : EuclideanSpace ℂ W) (g : EuclideanSpace ℂ V) :
    ⟪f,M.weightedWindow t w W V g⟫_ℂ =
      (t:ℂ)⁻¹ * ∑ p ∈ M.edgePairs W V, star (f p.1) *
        (M.sampleWeight t w (M.packEdge p.1.val p.2.val.1) : ℂ) * g p.2 := by
  simp only [weightedWindow,PiLp.inner_apply,RCLike.inner_apply',starRingEnd_apply,windowKernel_apply,mul_sum,
    edgePairs,sum_filter,Fintype.sum_prod_type]
  exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by split_ifs <;> ring

end GradedModel

end NilpotentActions
end

noncomputable section
open MeasureTheory Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {t B J Q N : ℕ}
local instance sampleEntryIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq
variable {W V : Finset M.IncidenceRow} {w : M.CutoffVertical}

/-- Each contributing lattice edge has both endpoints in the two windows.
Their labels are the cells of the shifted real endpoints. -/
def CoversEdges (B t : ℕ) (w : M.CutoffVertical) (cX : W → M.CellIndex J)
    (cY : V → M.CellIndex J) : Prop :=
  ∀ z, M.sampleWeight t w z ≠ 0 →
    (∃ r : W, r.val = M.leftEndpoint z ∧
      M.incidenceLeft (M.edgePoint t w z) ∈ M.incidenceCell B J (cX r)) ∧
    (∃ s : V, s.val = M.rightEndpoint z ∧
      M.incidenceRight (M.edgePoint t w z) ∈ M.incidenceCell B J (cY s))

def localRow (W : Finset M.IncidenceRow) (r : W) : M.LatticeRow := M.latticeRowSplit.symm r.val

def localSynthesis (Q N : ℕ) (cX : W → M.CellIndex J) :=
  incidenceSynthesis Q N cX (M.localRow W)

def retainedOperator (Q N t : ℕ) (w : M.CutoffVertical)
    (cX : W → M.CellIndex J) (cY : V → M.CellIndex J) :=
  (M.localSynthesis Q N cX).adjoint ∘L M.weightedWindow t w W V ∘L M.localSynthesis Q N cY

theorem edgeTest_nonzero {D : M.CellIndex J × M.CellIndex J} {z : M.LatticeEdge}
    (hz : M.edgeTest t B D w z ≠ 0) : M.sampleWeight t w z ≠ 0 := by
  intro h
  apply hz
  change M.edgeIntegrand B D (M.edgePoint t w z) = 0
  rw [edgeIntegrand_apply]
  unfold sampleWeight at h
  simp [h]

omit [M.ProductLaws] in
theorem cell_at_entry (hB : 0 < B) (hJ : 0 < J) (D : M.CellIndex J)
    {c : M.CellIndex J} {p : M.RealIncidenceRow} (hp : p ∈ M.incidenceCell B J c) :
    p ∈ M.incidenceCell B J D ↔ c = D :=
  ⟨fun h => (M.incidenceCell_unique hB hJ (M.incidenceCell_subset hB c hp)).unique hp h,
    fun h => h ▸ hp⟩

theorem localSynthesis_single (Q N : ℕ) (c : W → M.CellIndex J)
    (d : M.CellIndex J) (a : M.IncidenceLabel Q) (x : W) :
    M.localSynthesis Q N c (EuclideanSpace.single (d,a) 1) x =
      if c x = d then (Real.sqrt N : ℂ)⁻¹ * retainedCharacter (M.localRow W) a x else 0 := by
  rw [localSynthesis,incidenceSynthesis,cellSynthesis_apply]
  by_cases h : c x = d <;> simp [h]

set_option maxHeartbeats 650000 in
theorem weightedWindow_summand (hB : 0 < B) (hJ : 0 < J)
    {cX : W → M.CellIndex J} {cY : V → M.CellIndex J} (hc : M.CoversEdges B t w cX cY)
    (N : ℕ) (D : M.CellIndex J × M.CellIndex J) (a b : M.IncidenceLabel Q)
    {r : W} {s : V} (hr : (r,s) ∈ M.edgePairs W V) :
    let z := M.packEdge r.val s.val.1
    star (M.localSynthesis Q N cX (EuclideanSpace.single (D.1,a) 1) r) *
      (M.sampleWeight t w z : ℂ) * M.localSynthesis Q N cY (EuclideanSpace.single (D.2,b) 1) s =
      (N : ℂ)⁻¹ * (M.edgeCharacter a b z * M.edgeTest t B D w z) := by
  intro z
  obtain ⟨hr₀,hs₀⟩ := M.edgePairs_ends hr
  have hX : M.localRow W r = M.edgeTail z := by
    rw [localRow,← hr₀,leftEndpoint,Equiv.symm_apply_apply]
  have hY : M.localRow V s = M.edgeHead z := by
    rw [localRow,← hs₀,rightEndpoint,Equiv.symm_apply_apply]
  have hχ : M.edgeCharacter a b z =
      star (retainedCharacter (M.localRow W) a r) * retainedCharacter (M.localRow V) b s := by
    have h₁ : cellResidue (M.localRow W) (a.1.val+1) r = cellResidue M.edgeTail (a.1.val+1) z := by
      funext i
      simp [cellResidue,hX]
    have h₂ : cellResidue (M.localRow V) (b.1.val+1) s = cellResidue M.edgeHead (b.1.val+1) z := by
      funext i
      simp [cellResidue,hY]
    simp only [edgeCharacter,retainedCharacter,h₁,h₂]
  rw [hχ]
  have he : M.edgeTest t B D w z =
      if M.incidenceLeft (M.edgePoint t w z) ∈ M.incidenceCell B J D.1 ∧
        M.incidenceRight (M.edgePoint t w z) ∈ M.incidenceCell B J D.2
      then (M.sampleWeight t w z : ℂ) else 0 := M.edgeIntegrand_apply _ _ _
  rw [he]
  by_cases hW : M.sampleWeight t w z = 0
  · simp [hW]
  obtain ⟨⟨r',hr',hx⟩,⟨s',hs',hy⟩⟩ := hc z hW
  have hrr : r' = r := Subtype.ext (hr'.trans hr₀)
  have hss : s' = s := Subtype.ext (hs'.trans hs₀)
  subst r' s'
  rw [M.cell_at_entry hB hJ _ hx,M.cell_at_entry hB hJ _ hy,
    M.localSynthesis_single,M.localSynthesis_single]
  have hsqrt : (Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹ = (N : ℂ)⁻¹ := by
    rw [← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast]
  by_cases h₁ : cX r = D.1 <;> by_cases h₂ : cY s = D.2 <;>
    simp only [h₁,h₂,ite_true,ite_false,true_and,false_and,and_false,
      star_mul,star_zero,Complex.star_def,map_inv₀,Complex.conj_ofReal,
      zero_mul,mul_zero,← hsqrt] <;> ring

theorem retainedOperator_coord (Q N t : ℕ) (cX : W → M.CellIndex J) (cY : V → M.CellIndex J)
    (w : M.CutoffVertical) (i : M.CellIndex J × M.IncidenceLabel Q)
    (v : M.IncidenceCoefficients Q J) :
    M.retainedOperator Q N t w cX cY v i =
      ⟪M.localSynthesis Q N cX (EuclideanSpace.single i 1),
        M.weightedWindow t w W V (M.localSynthesis Q N cY v)⟫_ℂ := by
  rw [retainedOperator,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right]
  simp [EuclideanSpace.inner_single_left]

theorem retainedOperator_entry (hB : 0 < B) (hJ : 0 < J)
    {cX : W → M.CellIndex J} {cY : V → M.CellIndex J} (hc : M.CoversEdges B t w cX cY)
    (N : ℕ) (D : M.CellIndex J × M.CellIndex J) (a b : M.IncidenceLabel Q) :
    M.retainedOperator Q N t w cX cY (EuclideanSpace.single (D.2,b) 1) (D.1,a) =
      (t:ℂ)⁻¹ * ((N:ℂ)⁻¹ * ∑' z, M.edgeCharacter a b z * M.edgeTest t B D w z) := by
  have hs (z : M.LatticeEdge) (hz : M.edgeCharacter a b z * M.edgeTest t B D w z ≠ 0) :
      M.leftEndpoint z ∈ W ∧ M.rightEndpoint z ∈ V := by
    obtain ⟨⟨r,hr,_⟩,⟨s,hs,_⟩⟩ := hc z (M.edgeTest_nonzero
      (fun h => hz (mul_eq_zero_of_right _ h)))
    exact ⟨hr ▸ r.property,hs ▸ s.property⟩
  rw [M.retainedOperator_coord,M.weightedWindow_inner,
    M.edgePairs_sum W V (fun z => M.edgeCharacter a b z * M.edgeTest t B D w z) hs]
  apply congrArg ((t:ℂ)⁻¹ * ·)
  rw [mul_sum]
  apply sum_congr rfl
  rintro ⟨r,s⟩ hp
  exact M.weightedWindow_summand hB hJ hc N D a b hp

theorem retainedOperator_entry_weight (hB : 0 < B) (hJ : 0 < J)
    {cX : W → M.CellIndex J} {cY : V → M.CellIndex J} (hc : M.CoversEdges B t w cX cY)
    (hn : (t:ℝ) * N * Fintype.card (M.CellIndex J) =
      volume.real (M.incidenceCube B) * (t:ℝ)^M.homogeneousDimension)
    (D : M.CellIndex J × M.CellIndex J) (a b : M.IncidenceLabel Q) :
    M.retainedOperator Q N t w cX cY (EuclideanSpace.single (D.2,b) 1) (D.1,a) =
      (Fintype.card (M.CellIndex J) : ℂ) * (volume.real (M.incidenceCube B) : ℂ)⁻¹ *
        M.edgeFourierSum t B D w a b := by
  have h : (t:ℂ) * N * Fintype.card (M.CellIndex J) =
      (volume.real (M.incidenceCube B) : ℂ) * (t:ℂ)^M.homogeneousDimension := by
    simpa using congrArg Complex.ofReal hn
  have hj : (Fintype.card (M.CellIndex J) : ℂ) ≠ 0 := by
    exact_mod_cast (M.cellIndex_card_pos hJ).ne'
  rw [M.retainedOperator_entry hB hJ hc,edgeFourierSum]
  rw [← mul_assoc,← mul_inv,← mul_assoc,mul_assoc (Fintype.card (M.CellIndex J) : ℂ),
    ← mul_inv,← h]
  conv_rhs => rw [mul_inv,mul_comm ((t:ℂ)*N)⁻¹,← mul_assoc,mul_inv_cancel₀ hj,one_mul]

end GradedModel

end NilpotentActions
end

noncomputable section
open MeasureTheory Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {t h B Q J N : ℕ}
local instance retainedIndexFintype : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

theorem coefficientModel_single [NeZero h] (B : ℕ) (D : M.CellIndex J × M.CellIndex J)
    (a b : M.IncidenceLabel Q) (ha : a.1.val+1 ∣ h) (hb : b.1.val+1 ∣ h) :
    M.coefficientModel B Q J (EuclideanSpace.single (D.2,b) 1) (D.1,a) =
      M.incidenceFourierEntry (retainedFrequency h a) (retainedFrequency h b) *
        M.cellMatrix B J D.1 D.2 := by
  rcases a with ⟨n,a⟩
  rcases b with ⟨m,b⟩
  change n.val+1 ∣ h at ha
  change m.val+1 ∣ h at hb
  rw [M.coefficientModel_apply]
  by_cases he : n = m
  · subst m
    rw [retainedFrequency,retainedFrequency,M.incidenceFourierEntry_reduce ha]
    rw [sum_eq_single b]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  · have hne : addOrderOf (retainedFrequency h (⟨n,a⟩ : M.IncidenceLabel Q)) ≠
        addOrderOf (retainedFrequency h (⟨m,b⟩ : M.IncidenceLabel Q)) := by
      change addOrderOf (liftFrequency h ∘ a.val) ≠ addOrderOf (liftFrequency h ∘ b.val)
      rw [coordinateLift_order ha,coordinateLift_order hb,a.property,b.property]
      exact fun hx => he (Fin.ext (Nat.succ.inj hx))
    rw [M.incidenceFourierEntry_zero _ _ hne,zero_mul]
    apply sum_eq_zero
    intro j _
    have hn : (⟨n,j⟩ : M.IncidenceLabel Q) ≠ ⟨m,b⟩ := fun h => he (congrArg Sigma.fst h)
    simp [hn]

variable [M.AxisLaws]

theorem retainedEntry_error (hB : M.IsIncidenceRadius B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t Q J N : ℕ}, Q^2 ≤ t → 0 < J →
      ∀ {w : M.CutoffVertical}, ‖w‖ ≤ 1 →
      ∀ {W V : Finset M.IncidenceRow} {cX : W → M.CellIndex J} {cY : V → M.CellIndex J},
      M.CoversEdges B t w cX cY →
      (t:ℝ) * N * Fintype.card (M.CellIndex J) =
        volume.real (M.incidenceCube B) * (t:ℝ)^M.homogeneousDimension →
      ∀ D : M.CellIndex J × M.CellIndex J, ∀ a b : M.IncidenceLabel Q,
      ‖(M.retainedOperator Q N t w cX cY - M.coefficientModel B Q J)
        (EuclideanSpace.single (D.2,b) 1) (D.1,a)‖ ≤
        C * (Fintype.card (M.CellIndex J) : ℝ) * ((Q:ℝ)^2/t) := by
  obtain ⟨E,hE,hK⟩ := M.edgeFourierSum_error
  let μ := volume.real (M.incidenceCube B)
  have hμ : 0 ≤ μ := measureReal_nonneg
  refine ⟨μ⁻¹ * E,by positivity,?_⟩
  intro t Q J N ht hJ w hw W V cX cY hc hn D a b
  let h := Nat.lcm (a.1.val+1) (b.1.val+1)
  have ha : a.1.val+1 ∣ h := Nat.dvd_lcm_left _ _
  have hb : b.1.val+1 ∣ h := Nat.dvd_lcm_right _ _
  let : NeZero h := ⟨Nat.lcm_ne_zero (by positivity) (by positivity)⟩
  have hh : h ≤ Q^2 := by
    rw [sq]
    exact (Nat.lcm_le_mul (Nat.succ_pos _) (Nat.succ_pos _)).trans (Nat.mul_le_mul a.1.isLt b.1.isLt)
  have hh' : (h:ℝ) ≤ (Q:ℝ)^2 := by exact_mod_cast hh
  have he := hK (hh.trans ht) w hw J B Q D a b ha hb
  rw [sub_apply,PiLp.sub_apply,M.retainedOperator_entry_weight hB.1 hJ hc hn,
    M.coefficientModel_single B D a b ha hb,M.cellMatrix_volume hB D,mul_left_comm
      (M.incidenceFourierEntry _ _) ((Fintype.card (M.CellIndex J):ℂ) * _),
    ← mul_sub,norm_mul,norm_mul,Complex.norm_natCast,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg hμ]
  have h₁ := he.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hh' (Nat.cast_nonneg t)) hE)
  refine (mul_le_mul_of_nonneg_left h₁ (mul_nonneg (Nat.cast_nonneg _)
    (inv_nonneg.mpr hμ))).trans_eq ?_
  ring

omit [M.ProductLaws] [M.AxisLaws] in
theorem retainedOperator_norm (T : M.IncidenceCoefficients Q J →L[ℂ] M.IncidenceCoefficients Q J)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ D : M.CellIndex J × M.CellIndex J, ∀ a b : M.IncidenceLabel Q,
      ‖T (EuclideanSpace.single (D.2,b) 1) (D.1,a)‖ ≤ δ) :
    ‖T‖ ≤ (Fintype.card (M.CellIndex J × M.IncidenceLabel Q) : ℝ) * δ := by
  apply @coordinate_entry_norm (M.CellIndex J × M.IncidenceLabel Q) _
    (inferInstance : DecidableEq (M.CellIndex J × M.IncidenceLabel Q)) T _ hδ
  rintro ⟨i,a⟩ ⟨j,b⟩
  have hs (d₁ d₂ : DecidableEq (M.CellIndex J × M.IncidenceLabel Q)) :
      @EuclideanSpace.single (M.CellIndex J × M.IncidenceLabel Q) ℂ _ d₁ (j,b) 1 =
      @EuclideanSpace.single (M.CellIndex J × M.IncidenceLabel Q) ℂ _ d₂ (j,b) 1 := by
    rw [Subsingleton.elim d₁ d₂]
  refine Eq.trans_le ?_ (h (i,j) a b)
  apply congrArg (fun z : M.IncidenceCoefficients Q J => ‖T z (i,a)‖)
  exact hs _ _

omit [M.ProductLaws] [M.AxisLaws] in
theorem retainedDimension_bound (Q J t : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    (Fintype.card (M.CellIndex J × M.IncidenceLabel Q) : ℝ) *
      (C * (Fintype.card (M.CellIndex J) : ℝ) * ((Q:ℝ)^2/t)) ≤
    C * (Q:ℝ)^(Fintype.card M.verticalIndices+4) *
      (J:ℝ)^(2*(Fintype.card M.verticalIndices+1)) / t := by
  let δ := C * (Fintype.card (M.CellIndex J) : ℝ) * ((Q:ℝ)^2/t)
  have hd : 0 ≤ δ := by unfold δ; positivity
  change _ * δ ≤ _
  rw [Fintype.card_prod,Nat.cast_mul]
  have hq : (Fintype.card (M.IncidenceLabel Q) : ℝ) ≤ (Q:ℝ)^(Fintype.card M.verticalIndices+2) := by
    exact_mod_cast M.incidenceLabel_card Q
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)) hd).trans_eq ?_
  have hj : Fintype.card (M.CellIndex J) = J^(Fintype.card M.verticalIndices+1) :=
    card_realCellIndex M.verticalIndices J
  unfold δ
  rw [hj,Nat.cast_pow,pow_add (Q:ℝ) (Fintype.card M.verticalIndices+2) 2,
    mul_comm 2 (Fintype.card M.verticalIndices+1),pow_mul]
  ring


/-- The number of characters costs at most one power of Q per group
coordinate. Dividing by the cell mass and summing over the cells costs
two powers of J per row coordinate. -/
theorem retained_entries (hB : M.IsIncidenceRadius B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t Q J N : ℕ}, Q^2 ≤ t → 0 < J →
      ∀ {w : M.CutoffVertical}, ‖w‖ ≤ 1 →
      ∀ {W V : Finset M.IncidenceRow} {cX : W → M.CellIndex J} {cY : V → M.CellIndex J},
      M.CoversEdges B t w cX cY →
      (t:ℝ) * N * Fintype.card (M.CellIndex J) =
        volume.real (M.incidenceCube B) * (t:ℝ)^M.homogeneousDimension →
      ‖M.retainedOperator Q N t w cX cY - M.coefficientModel B Q J‖ ≤
        C * (Q:ℝ)^(Fintype.card M.verticalIndices+4) *
          (J:ℝ)^(2*(Fintype.card M.verticalIndices+1)) / t := by
  obtain ⟨C,hC,h⟩ := M.retainedEntry_error hB
  refine ⟨C,hC,?_⟩
  intro t Q J N ht hJ w hw W V cX cY hc hn
  have hd : 0 ≤ C * (Fintype.card (M.CellIndex J) : ℝ) * ((Q:ℝ)^2/t) := by positivity
  exact (M.retainedOperator_norm _ hd (h ht hJ hw hc hn)).trans (M.retainedDimension_bound Q J t hC)

end GradedModel

end NilpotentActions
end
