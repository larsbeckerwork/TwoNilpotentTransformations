module

public import Nilpotent.Geometry.ProductTiles

/-!
# Row observations
-/

@[expose] public section

noncomputable section
open Finset
open scoped ENNReal Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- Counting measure on either row space pushes forward to counting measure
on the fiber of the horizontal sum at -c. -/
theorem fiberRow_count (c : ℤ) (f : M.Slice c → ℝ≥0∞) :
    (∑' r : M.IncidenceRow, f (M.sliceYX c r)) = ∑' h, f h ∧
    (∑' s : M.IncidenceRow, f (M.sliceXY c s)) = ∑' h, f h :=
  ⟨(M.sliceYX c).tsum_eq f,(M.sliceXY c).tsum_eq f⟩

def fiberBall {c : ℤ} (g : M.Slice c) (R : ℝ) : Set (M.Slice c) :=
  {h | M.gaugeDist (M.latticeReal h.val) (M.latticeReal g.val) ≤ R}

def fiberBallEquiv {c : ℤ} (g : M.Slice c) (R : ℝ) :
    M.fiberBall g R ≃ M.latticeSliceBall R g.val where
  toFun h := ⟨⟨h.val.val,by
    rw [← M.gaugeDist_latticeReal]
    exact h.property⟩,h.val.property.trans g.property.symm⟩
  invFun h := ⟨⟨h.val.val,h.property.trans g.property⟩,by
    change M.gaugeDist (M.latticeReal h.val.val) (M.latticeReal g.val) ≤ R
    rw [M.gaugeDist_latticeReal]
    exact h.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fiberBall_finite {c : ℤ} (g : M.Slice c) {R : ℝ} (hR : 0 ≤ R) :
    (M.fiberBall g R).Finite := by
  let _ := M.finiteIndex
  let _ : Fintype M.sliceIndices := Fintype.ofFinite _
  exact Set.finite_coe_iff.mp (Finite.of_injective _
    ((M.fiberBallEquiv g R).trans (M.latticeSliceBallEquiv hR g.val)).injective)

theorem fiberBallCount {c : ℤ} (g : M.Slice c) {R : ℝ} (hR : 1 ≤ R) :
    letI := M.finiteIndex
    letI : Fintype M.sliceIndices := Fintype.ofFinite _
    R^M.rowDimension ≤ ((M.fiberBall g R).ncard : ℝ) ∧
    ((M.fiberBall g R).ncard : ℝ) ≤ 3^(Fintype.card M.sliceIndices)*R^M.rowDimension := by
  let _ := M.finiteIndex
  let _ : Fintype M.sliceIndices := Fintype.ofFinite _
  rw [← Nat.card_coe_set_eq,Nat.card_congr (M.fiberBallEquiv g R)]
  exact M.latticeSliceBall_count hR g.val

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical ContDiff
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d)

/-- Squared Euclidean norm of the weight-`j` layer in logarithmic coordinates. -/
def layerSquare (x : M.Index → ℝ) (j : ℕ) : ℝ :=
  letI := M.finiteIndex
  ∑ i ∈ univ.filter (fun i => M.weight i = j), (x i)^2

def smoothGaugePolynomial (x : M.Index → ℝ) : ℝ :=
  ∑ j ∈ Icc 1 d, (M.layerSquare x j)^(d.factorial / j)

def smoothGauge (g : M.Point ℝ) : ℝ :=
  (M.smoothGaugePolynomial g.coord) ^ (((2*d.factorial:ℕ):ℝ)⁻¹)

private theorem layer_exponent (j : ℕ) (hj : j ∈ Icc 1 d) :
    j * (2*(d.factorial / j)) = 2*d.factorial := by
  rw [mul_left_comm,Nat.mul_div_cancel' (Nat.dvd_factorial (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)]

private theorem smooth_degree_pos (d : ℕ) : 0 < 2*d.factorial :=
  Nat.mul_pos (by decide) (Nat.factorial_pos _)

private theorem layer_exponent_pos (j : ℕ) (hj : j ∈ Icc 1 d) : 0 < d.factorial / j := by
  by_contra! hn
  have h := layer_exponent j hj
  rw [Nat.eq_zero_of_le_zero hn,mul_zero,mul_zero] at h
  exact (smooth_degree_pos d).ne h

theorem layerSquare_nonneg (x : M.Index → ℝ) (j : ℕ) : 0 ≤ M.layerSquare x j := by
  let := M.finiteIndex
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem smoothGaugePolynomial_nonneg (x : M.Index → ℝ) : 0 ≤ M.smoothGaugePolynomial x :=
  sum_nonneg fun _ _ => pow_nonneg (M.layerSquare_nonneg _ _) _

theorem smoothGauge_nonneg (g : M.Point ℝ) : 0 ≤ M.smoothGauge g :=
  Real.rpow_nonneg (M.smoothGaugePolynomial_nonneg _) _

theorem smoothGauge_pow (g : M.Point ℝ) :
    M.smoothGauge g ^ (2*d.factorial) = M.smoothGaugePolynomial g.coord :=
  Real.rpow_inv_natCast_pow (M.smoothGaugePolynomial_nonneg _) (smooth_degree_pos d).ne'

theorem gauge_le_smoothGauge (g : M.Point ℝ) : M.gauge g ≤ M.smoothGauge g := by
  let := M.finiteIndex
  apply (M.gauge_le_iff g (M.smoothGauge_nonneg g)).mpr
  intro i
  have hi : M.weight i ∈ Icc 1 d := mem_Icc.mpr ⟨M.positive i,M.bound i⟩
  have he : 0 < 2*(d.factorial / M.weight i) :=
    Nat.mul_pos (by decide) (layer_exponent_pos _ hi)
  have hs : (g.coord i)^2 ≤ M.layerSquare g.coord (M.weight i) :=
    single_le_sum (f := fun k => (g.coord k)^2) (fun _ _ => sq_nonneg _)
      (mem_filter.mpr ⟨mem_univ i,rfl⟩)
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (pow_nonneg (M.smoothGauge_nonneg _) _) he.ne').mp
  rw [← pow_mul,layer_exponent _ hi,M.smoothGauge_pow,pow_mul,sq_abs]
  exact (pow_le_pow_left₀ (sq_nonneg _) hs _).trans
    (single_le_sum (f := fun j => M.layerSquare g.coord j ^ (d.factorial/j))
      (fun _ _ => pow_nonneg (M.layerSquare_nonneg _ _) _) hi)

private theorem layerSquare_dilate (r : ℝ) (g : M.Point ℝ) (j : ℕ) :
    M.layerSquare (M.dilate r g).coord j = (r^j)^2 * M.layerSquare g.coord j := by
  let := M.finiteIndex
  unfold layerSquare
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [dilate,(mem_filter.mp hi).2,mul_pow]

theorem smoothGauge_dilate {r : ℝ} (hr : 0 ≤ r) (g : M.Point ℝ) :
    M.smoothGauge (M.dilate r g) = r*M.smoothGauge g := by
  apply (pow_left_inj₀ (M.smoothGauge_nonneg _) (mul_nonneg hr (M.smoothGauge_nonneg _))
    (smooth_degree_pos d).ne').mp
  rw [M.smoothGauge_pow,mul_pow,M.smoothGauge_pow]
  unfold smoothGaugePolynomial
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [M.layerSquare_dilate,mul_pow,← pow_mul,← pow_mul,layer_exponent j hj]

theorem contDiff_smoothGaugePolynomial :
    letI := M.finiteIndex
    ContDiff ℝ ∞ M.smoothGaugePolynomial := by
  let := M.finiteIndex
  unfold smoothGaugePolynomial
  refine ContDiff.sum fun j _ => ContDiff.pow ?_ _
  unfold layerSquare
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ : M.Index => ℝ) i).pow _

variable [M.ProductLaws]

theorem smoothGauge_one : M.smoothGauge 1 = 0 := by
  have h := M.smoothGauge_dilate (le_refl (0:ℝ)) 1
  rw [show M.dilate (0:ℝ) 1 = 1 from map_one (M.dilationHom 0),zero_mul] at h
  exact h

theorem smoothGauge_eq_zero_iff (g : M.Point ℝ) : M.smoothGauge g = 0 ↔ g = 1 := by
  constructor
  · intro h
    exact (M.gauge_eq_zero_iff _).mp
      (le_antisymm ((M.gauge_le_smoothGauge _).trans h.le) (M.gauge_nonneg _))
  · rintro rfl
    exact M.smoothGauge_one

theorem smoothGauge_inv (g : M.Point ℝ) : M.smoothGauge g⁻¹ = M.smoothGauge g := by
  let := M.finiteIndex
  have h (j : ℕ) : M.layerSquare (g⁻¹).coord j = M.layerSquare g.coord j := by
    unfold layerSquare
    apply sum_congr rfl
    intro i _
    change (-g.coord i)^2 = _
    rw [neg_sq]
  simp only [smoothGauge,smoothGaugePolynomial,h]

theorem contDiffAt_smoothGauge (g : M.Point ℝ) (hg : g ≠ 1) :
    letI := M.finiteIndex
    ContDiffAt ℝ ∞ (fun x : M.Index → ℝ => M.smoothGauge ⟨x⟩) g.coord := by
  let := M.finiteIndex
  have hp : 0 < M.smoothGauge g :=
    lt_of_le_of_ne (M.smoothGauge_nonneg _) (Ne.symm (mt (M.smoothGauge_eq_zero_iff g).mp hg))
  have hn : M.smoothGaugePolynomial g.coord ≠ 0 := by
    rw [← M.smoothGauge_pow]
    exact (pow_pos hp _).ne'
  exact M.contDiff_smoothGaugePolynomial.contDiffAt.rpow_const_of_ne hn

end NilpotentActions.GradedModel
end

noncomputable section
open scoped ContDiff NNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- On a bounded set of second arguments, varying the first argument from the
identity costs at most a constant times its gauge. -/
private theorem log_perturb_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : (M.Index → ℝ) × (M.Index → ℝ) → Y)
    (hf : letI := M.finiteIndex; ContDiff ℝ ∞ f) (A : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h g : M.Point ℝ, M.gauge h ≤ 1 → M.gauge g ≤ A →
      dist (f (h.coord,g.coord)) (f ((1 : M.Point ℝ).coord,g.coord)) ≤ C * M.gauge h := by
  let := M.finiteIndex
  let U := (M.Index → ℝ) × (M.Index → ℝ)
  let R := (max 1 A)^d
  have hA : (1:ℝ) ≤ max 1 A := le_max_left _ _
  have hR : 1 ≤ R := one_le_pow₀ hA
  obtain ⟨K,hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : U) R) (isCompact_closedBall (0 : U) R)
  refine ⟨max 1 (K:ℝ),le_max_left _ _,?_⟩
  intro h g hh hg
  have hh' : ‖h.coord‖ ≤ M.gauge h := by
    apply (pi_norm_le_iff_of_nonneg (M.gauge_nonneg h)).mpr
    intro i
    exact ((M.gauge_le_iff h (M.gauge_nonneg h)).mp le_rfl i).trans
      ((pow_le_pow_of_le_one (M.gauge_nonneg h) hh (M.positive i)).trans_eq (pow_one _))
  have hg' : ‖g.coord‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hR)).mpr
    intro i
    exact ((M.gauge_le_iff g (zero_le_one.trans hA)).mp (hg.trans (le_max_right _ _)) i).trans
      (pow_le_pow_right₀ hA (M.bound i))
  have hb (x : M.Index → ℝ) (hx : ‖x‖ ≤ R) : (x,g.coord) ∈ Metric.closedBall (0 : U) R := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le hx hg'
  have h0 : (1 : M.Point ℝ).coord = 0 := rfl
  rw [h0]
  have hz : ‖(0 : M.Index → ℝ)‖ ≤ R := by rw [norm_zero]; exact zero_le_one.trans hR
  refine (hK.dist_le_mul _ (hb _ (hh'.trans (hh.trans hR))) _ (hb _ hz)).trans ?_
  simp only [Prod.dist_eq,dist_self,dist_zero_right,max_eq_left (norm_nonneg _)]
  exact mul_le_mul (le_max_right _ _) hh' (norm_nonneg _) (zero_le_one.trans (le_max_left _ _))

private theorem contDiff_log_product :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun p : (M.Index → ℝ) × (M.Index → ℝ) =>
      ((⟨p.1⟩ : M.Point ℝ)*(⟨p.2⟩ : M.Point ℝ)).coord) := by
  let := M.finiteIndex
  exact contDiff_pi.mpr M.contDiff_productCoord

theorem smoothGauge_pow_local :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h g : M.Point ℝ, M.gauge h ≤ 1 → M.gauge g ≤ 1 →
      |M.smoothGauge (h*g) ^ (2*d.factorial) - M.smoothGauge g ^ (2*d.factorial)| ≤
        C * M.gauge h := by
  let := M.finiteIndex
  let f := fun p : (M.Index → ℝ) × (M.Index → ℝ) =>
    M.smoothGaugePolynomial ((⟨p.1⟩ : M.Point ℝ)*(⟨p.2⟩ : M.Point ℝ)).coord
  have hf : ContDiff ℝ ∞ f := M.contDiff_smoothGaugePolynomial.comp M.contDiff_log_product
  obtain ⟨C,hC,h⟩ := M.log_perturb_bound f hf 1
  refine ⟨C,hC,fun a g ha hg => ?_⟩
  rw [M.smoothGauge_pow,M.smoothGauge_pow]
  have h' := h a g ha hg
  change dist (M.smoothGaugePolynomial (a*g).coord) (M.smoothGaugePolynomial (1*g).coord) ≤ _ at h'
  rwa [one_mul,Real.dist_eq] at h'

set_option maxHeartbeats 600000 in
private theorem contDiff_log_conjugate :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun p : (M.Index → ℝ) × (M.Index → ℝ) =>
      ((⟨p.2⟩ : M.Point ℝ)*(⟨p.1⟩ : M.Point ℝ)*(⟨p.2⟩ : M.Point ℝ)⁻¹).coord) := by
  let := M.finiteIndex
  let U := (M.Index → ℝ) × (M.Index → ℝ)
  let P := fun p : U => ((⟨p.1⟩ : M.Point ℝ)*(⟨p.2⟩ : M.Point ℝ)).coord
  have hP : ContDiff ℝ ∞ P := M.contDiff_log_product
  have hswap : ContDiff ℝ ∞ (fun p : U => (p.2,p.1)) := contDiff_snd.prodMk contDiff_fst
  have hpa : ContDiff ℝ ∞ (fun p : U => P (p.2,p.1)) := hP.comp hswap
  have hinv : ContDiff ℝ ∞ (fun p : U => -p.2) := contDiff_snd.neg
  have hm : ContDiff ℝ ∞ (fun p : U => (P (p.2,p.1),-p.2)) := hpa.prodMk hinv
  change ContDiff ℝ ∞ (P ∘ fun p : U => (P (p.2,p.1),-p.2))
  exact hP.comp hm

theorem conjugate_coord_local (A : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a g : M.Point ℝ, M.gauge a ≤ A → M.gauge g ≤ 1 →
      ∀ i, |(a*g*a⁻¹).coord i| ≤ C * M.gauge g := by
  let := M.finiteIndex
  obtain ⟨C,hC,h⟩ := M.log_perturb_bound _ M.contDiff_log_conjugate A
  refine ⟨C,hC,fun a g ha hg i => ?_⟩
  have h' := h g a hg ha
  change dist (a*g*a⁻¹).coord (a*1*a⁻¹).coord ≤ _ at h'
  rw [mul_one,mul_inv_cancel,show (1 : M.Point ℝ).coord = 0 from rfl,dist_zero_right] at h'
  exact (norm_le_pi_norm (a*g*a⁻¹).coord i).trans h'

end NilpotentActions.GradedModel
end

noncomputable section
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

private theorem abs_sub_one_le_abs_pow_sub_one {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    |x-1| ≤ |x^n-1| := by
  rcases le_total x 1 with h|h
  · have hp : x^n ≤ x := (pow_le_pow_of_le_one hx h hn).trans_eq (pow_one _)
    rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr (hp.trans h))]
    linarith
  · have hp : x ≤ x^n := (pow_one x).symm.trans_le (pow_le_pow_right₀ h hn)
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (h.trans hp))]
    linarith

theorem smoothGauge_upper : ∃ C : ℝ, 1 ≤ C ∧ ∀ g : M.Point ℝ,
    M.smoothGauge g ≤ C * M.gauge g := by
  obtain ⟨C,hC,h⟩ := M.smoothGauge_pow_local
  have hn : 0 < 2*d.factorial := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  have hunit (u : M.Point ℝ) (hu : M.gauge u ≤ 1) : M.smoothGauge u ≤ C := by
    have h1 : M.gauge 1 ≤ 1 := ((M.gauge_eq_zero_iff 1).mpr rfl).le.trans zero_le_one
    have hp := h u 1 hu h1
    rw [mul_one,M.smoothGauge_one,zero_pow hn.ne',sub_zero,
      abs_of_nonneg (pow_nonneg (M.smoothGauge_nonneg u) _)] at hp
    rcases le_total (M.smoothGauge u) 1 with hv|hv
    · exact hv.trans hC
    · exact (pow_one _).symm.trans_le
        ((pow_le_pow_right₀ hv hn).trans (hp.trans
          (mul_le_of_le_one_right (zero_le_one.trans hC) hu)))
  refine ⟨C,hC,fun g => ?_⟩
  rcases (M.gauge_nonneg g).eq_or_lt with hg|hg
  · rw [(M.gauge_eq_zero_iff _).mp hg.symm,M.smoothGauge_one,
      (M.gauge_eq_zero_iff _).mpr rfl,mul_zero]
  · have hz := inv_pos.mpr hg
    have h' := hunit (M.dilate (M.gauge g)⁻¹ g) (by
      rw [M.gauge_dilate hz,inv_mul_cancel₀ hg.ne'])
    rwa [M.smoothGauge_dilate hz.le,← div_eq_inv_mul,div_le_iff₀ hg] at h'

/-- Normalization fixes the second gauge at one. Monotonicity of integer powers
then transfers the polynomial estimate to its positive root. -/
theorem smoothGauge_difference :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h g : M.Point ℝ,
      |M.smoothGauge (h*g) - M.smoothGauge g| ≤ C * M.gauge h := by
  obtain ⟨C,hC,hupper⟩ := M.smoothGauge_upper
  obtain ⟨L,hL,hloc⟩ := M.smoothGauge_pow_local
  let K := max L (C*(M.gaugeConstant*2))
  have hK : 1 ≤ K := hL.trans (le_max_left _ _)
  refine ⟨K,hK,fun h g => ?_⟩
  rcases le_or_gt (M.smoothGauge g) (M.gauge h) with hbig|hsmall
  · have h₁ : M.smoothGauge g ≤ K * M.gauge h :=
      hbig.trans (le_mul_of_one_le_left (M.gauge_nonneg h) hK)
    have h₂ : M.smoothGauge (h*g) ≤ K*M.gauge h := by
      calc
        _ ≤ C * (M.gaugeConstant*(M.gauge h+M.gauge g)) :=
          (hupper _).trans (mul_le_mul_of_nonneg_left (M.gauge_mul _ _) (zero_le_one.trans hC))
        _ ≤ C * (M.gaugeConstant*(M.gauge h+M.gauge h)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (add_le_add le_rfl ((M.gauge_le_smoothGauge _).trans hbig))
            (zero_le_one.trans M.one_le_gaugeConstant)) (zero_le_one.trans hC)
        _ = C * (M.gaugeConstant*2) * M.gauge h := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (M.gauge_nonneg _)
    exact abs_le.mpr ⟨by linarith only [h₁,M.smoothGauge_nonneg (h*g)],
      by linarith only [h₂,M.smoothGauge_nonneg g]⟩
  · have hg := (M.gauge_nonneg h).trans_lt hsmall
    let z := (M.smoothGauge g)⁻¹
    have hz : 0 < z := inv_pos.mpr hg
    have hu : M.smoothGauge (M.dilate z g) = 1 := by
      rw [M.smoothGauge_dilate hz.le,inv_mul_cancel₀ hg.ne']
    have hh : M.gauge (M.dilate z h) ≤ 1 := by
      rw [M.gauge_dilate hz,← div_eq_inv_mul,div_le_iff₀ hg,one_mul]
      exact hsmall.le
    have hp := hloc _ _ hh ((M.gauge_le_smoothGauge _).trans hu.le)
    rw [hu,one_pow] at hp
    have hn : 0 < 2*d.factorial := Nat.mul_pos (by decide) (Nat.factorial_pos _)
    have hb := (abs_sub_one_le_abs_pow_sub_one (M.smoothGauge_nonneg _) hn).trans hp
    rw [← hu,show M.dilate z h*M.dilate z g = M.dilate z (h*g) from
        (map_mul (M.dilationHom z) h g).symm,
      M.smoothGauge_dilate hz.le,M.smoothGauge_dilate hz.le,M.gauge_dilate hz,
      ← mul_sub,abs_mul,abs_of_pos hz,mul_left_comm L] at hb
    exact ((mul_le_mul_iff_right₀ hz).mp hb).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (M.gauge_nonneg _))

/-- Conjugation by a bounded element costs at most a fixed multiple of
`R + R^(1/d)` on the gauge ball of radius `R`. -/
theorem gauge_conjugate (A : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a g : M.Point ℝ) (R : ℝ), M.gauge a ≤ A → M.gauge g ≤ R →
      M.gauge (a*g*a⁻¹) ≤ C*(R + R^((d:ℝ)⁻¹)) := by
  obtain ⟨C,hC,hcoord⟩ := M.conjugate_coord_local A
  have hC₀ := zero_le_one.trans hC
  have hd := (M.positive M.xIndex).trans_le (M.bound M.xIndex)
  have hsmall (a g : M.Point ℝ) {R : ℝ} (ha : M.gauge a ≤ A)
      (hg : M.gauge g ≤ R) (hR : R ≤ 1) :
      M.gauge (a*g*a⁻¹) ≤ C*R^((d:ℝ)⁻¹) := by
    have h₀ := (M.gauge_nonneg g).trans hg
    have hroot := Real.rpow_nonneg h₀ ((d:ℝ)⁻¹)
    have hroot' : R^((d:ℝ)⁻¹) ≤ 1 := Real.rpow_le_one h₀ hR (by positivity)
    apply (M.gauge_le_iff _ (mul_nonneg hC₀ hroot)).mpr
    intro i
    rw [mul_pow]
    have h₁ : C ≤ C^M.weight i :=
      (pow_one C).symm.trans_le (pow_le_pow_right₀ hC (M.positive i))
    have h₂ : R ≤ (R^((d:ℝ)⁻¹))^M.weight i :=
      (Real.rpow_inv_natCast_pow h₀ hd.ne').symm.trans_le
        (pow_le_pow_of_le_one hroot hroot' (M.bound i))
    exact (hcoord a g ha (hg.trans hR) i).trans
      (mul_le_mul h₁ (hg.trans h₂) (M.gauge_nonneg _) (pow_nonneg hC₀ _))
  refine ⟨C,hC,fun a g R ha hg => ?_⟩
  have h₀ := (M.gauge_nonneg g).trans hg
  rcases le_or_gt R 1 with hR|hR
  · exact (hsmall a g ha hg hR).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₀) hC₀)
  · have hR₀ := zero_lt_one.trans hR
    have hz := inv_pos.mpr hR₀
    have ha' : M.gauge (M.dilate R⁻¹ a) ≤ A := by
      rw [M.gauge_dilate hz,← div_eq_inv_mul]
      exact (div_le_self (M.gauge_nonneg a) hR.le).trans ha
    have hg' : M.gauge (M.dilate R⁻¹ g) ≤ 1 := by
      rw [M.gauge_dilate hz,← div_eq_inv_mul,div_le_one hR₀]
      exact hg
    have hm : M.dilate R⁻¹ (a*g*a⁻¹) =
        M.dilate R⁻¹ a*M.dilate R⁻¹ g*(M.dilate R⁻¹ a)⁻¹ := by
      change M.dilationHom R⁻¹ (a*g*a⁻¹) = _
      rw [map_mul,map_mul,map_inv]
      rfl
    have hb := hsmall _ _ ha' hg' le_rfl
    rw [← hm,M.gauge_dilate hz,← div_eq_inv_mul,Real.one_rpow,mul_one,div_le_iff₀ hR₀] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.rpow_nonneg h₀ _)) hC₀)

/-- The three estimates used for the observation densities in Section 13.
Only the conjugation constant requires a bound on the conjugating element. -/
theorem smoothGaugeBounds (A : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ g : M.Point ℝ, M.gauge g ≤ M.smoothGauge g ∧ M.smoothGauge g ≤ C * M.gauge g) ∧
      (∀ h g : M.Point ℝ, |M.smoothGauge (h*g) - M.smoothGauge g| ≤ C * M.gauge h) ∧
      (∀ (a g : M.Point ℝ) (R : ℝ), M.gauge a ≤ A → M.gauge g ≤ R →
        M.gauge (a*g*a⁻¹) ≤ C*(R + R^((d:ℝ)⁻¹))) := by
  obtain ⟨B,hB,hU⟩ := M.smoothGauge_upper
  obtain ⟨L,_,hL⟩ := M.smoothGauge_difference
  obtain ⟨K,_,hK⟩ := M.gauge_conjugate A
  let C := max B (max L K)
  have hBC : B ≤ C := le_max_left _ _
  have hLC : L ≤ C := (le_max_left L K).trans (le_max_right _ _)
  have hKC : K ≤ C := (le_max_right L K).trans (le_max_right _ _)
  refine ⟨C,hB.trans hBC,fun g => ⟨M.gauge_le_smoothGauge g,?_⟩,?_,?_⟩
  · exact (hU g).trans (mul_le_mul_of_nonneg_right hBC (M.gauge_nonneg _))
  · exact fun h g => (hL h g).trans (mul_le_mul_of_nonneg_right hLC (M.gauge_nonneg _))
  · intro a g R ha hg
    have hR := (M.gauge_nonneg g).trans hg
    exact (hK a g R ha hg).trans
      (mul_le_mul_of_nonneg_right hKC (add_nonneg hR (Real.rpow_nonneg hR _)))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- Exponential decay in the ambient gauge is summable on any horizontal fiber.
The bound is uniform in the center, the fiber, and the scale above one. -/
theorem fiberExponentialSum {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℤ} (m : M.Slice c) {t : ℝ}, 1 ≤ t →
      ∀ f : M.Slice c → ℝ, (∀ h, 0 ≤ f h) →
        (∀ h, f h ≤ Real.exp (-β *
          (M.gaugeDist (M.latticeReal h.val) (M.latticeReal m.val) / t))) →
        Summable f ∧ (∑' h, f h) ≤ C * t^M.rowDimension := by
  let := M.finiteIndex
  let : Fintype M.sliceIndices := Fintype.ofFinite _
  let b := M.rowDimension
  let B := (3:ℝ)^(Fintype.card M.sliceIndices)
  let u := fun n : ℕ => (n:ℝ)^b * Real.exp (-β*n)
  have hu : Summable u := Real.summable_pow_mul_exp_neg_nat_mul b hβ
  have hu₀ (n : ℕ) : 0 ≤ u n := by unfold u; positivity
  let C := B * Real.exp (2*β) * ∑' n, u n
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro c m t ht f hf hbound
  have ht₀ := zero_lt_one.trans_le ht
  let D := fun h : M.Slice c => M.gaugeDist (M.latticeReal h.val) (M.latticeReal m.val)
  let N := fun h => ⌈D h / t⌉₊ + 1
  have hN (h : M.Slice c) : D h / t ≤ N h ∧ (N h:ℝ) ≤ D h / t + 2 := by
    have hd : 0 ≤ D h := M.gauge_nonneg _
    have hceil := Nat.ceil_lt_add_one (div_nonneg hd ht₀.le)
    unfold N
    push_cast
    exact ⟨(Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one),by linarith⟩
  have hsum (S : Finset (M.Slice c)) : (∑ h ∈ S, f h) ≤ C * t^b := by
    let T := S.image N
    have hmap : ∀ h ∈ S, N h ∈ T := fun _ h => mem_image_of_mem N h
    rw [← sum_fiberwise_of_maps_to hmap]
    calc
      _ ≤ ∑ n ∈ T, (B * Real.exp (2*β) * t^b) * u n := by
        apply sum_le_sum
        intro n hn
        have hn₁ : 1 ≤ (n:ℝ) := by
          obtain ⟨h,_,rfl⟩ := mem_image.mp hn
          exact_mod_cast Nat.succ_pos _
        let U := S.filter (fun h => N h = n)
        have hr := one_le_mul_of_one_le_of_one_le hn₁ ht
        have hfin := M.fiberBall_finite m (zero_le_one.trans hr)
        have hsub : U ⊆ hfin.toFinset := by
          intro h hh
          rw [Set.Finite.mem_toFinset]
          change D h ≤ n*t
          rw [← div_le_iff₀ ht₀,← (mem_filter.mp hh).2]
          exact (hN h).1
        have hcard : (U.card:ℝ) ≤ B*((n:ℝ)*t)^b := by
          refine le_trans ?_ (M.fiberBallCount m hr).2
          rw [Set.ncard_eq_toFinset_card _ hfin]
          exact_mod_cast card_le_card hsub
        calc
          _ ≤ ∑ _h ∈ U, Real.exp (2*β) * Real.exp (-β*n) := by
            apply sum_le_sum
            intro h hh
            refine (hbound h).trans ?_
            rw [← Real.exp_add]
            apply Real.exp_monotone
            change -β*(D h/t) ≤ _
            have hh' := (hN h).2
            rw [(mem_filter.mp hh).2] at hh'
            linarith only [mul_le_mul_of_nonneg_left hh' hβ.le]
          _ = (U.card:ℝ) * (Real.exp (2*β) * Real.exp (-β*n)) := by simp
          _ ≤ B*((n:ℝ)*t)^b * (Real.exp (2*β) * Real.exp (-β*n)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = _ := by unfold u; rw [mul_pow]; ring
      _ ≤ B * Real.exp (2*β) * t^b * ∑' n, u n := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hu.sum_le_tsum T (fun _ _ => hu₀ _))
          (by unfold B; positivity)
      _ = C * t^b := by unfold C; ring
  have hs := summable_of_sum_le hf hsum
  exact ⟨hs,(hs.tsum_le_of_sum_le hsum).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ht₀.le _))⟩

def zeroFiberOrigin : M.Slice (0:ℤ) := ⟨1,by
  change (0:ℤ) + 0 = -0
  norm_num⟩

def observationKernel (t : ℝ) (h : M.Slice (0:ℤ)) : ℝ :=
  Real.exp (-M.smoothGauge (M.latticeReal h.val) / t)

def observationZ (t : ℝ) : ℝ := ∑' h, M.observationKernel t h

omit [M.ProductLaws] in
theorem observationKernel_pos (t : ℝ) (h : M.Slice (0:ℤ)) :
    0 < M.observationKernel t h := Real.exp_pos _

theorem observationZ_upper :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t : ℝ}, 1 ≤ t →
      Summable (M.observationKernel t) ∧ M.observationZ t ≤ C * t^M.rowDimension := by
  obtain ⟨C,hC,h⟩ := M.fiberExponentialSum zero_lt_one
  refine ⟨C,hC,fun {t} ht => h M.zeroFiberOrigin ht (M.observationKernel t)
    (fun u => (M.observationKernel_pos t u).le) ?_⟩
  intro u
  apply Real.exp_monotone
  change -M.smoothGauge _ / t ≤ -1 * (M.gaugeDist _ (M.latticeReal 1) / t)
  rw [M.latticeReal_one,gaugeDist,inv_one,mul_one,neg_one_mul,neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_right (M.gauge_le_smoothGauge _) (zero_le_one.trans ht))

theorem observationKernel_summable {t : ℝ} (ht : 1 ≤ t) : Summable (M.observationKernel t) := by
  obtain ⟨_,_,h⟩ := M.observationZ_upper
  exact (h ht).1

theorem observationZ_pos {t : ℝ} (ht : 1 ≤ t) : 0 < M.observationZ t :=
  (M.observationKernel_pos t M.zeroFiberOrigin).trans_le
    ((M.observationKernel_summable ht).le_tsum _ (fun u _ => (M.observationKernel_pos t u).le))

theorem observationZ_bounds :
    ∃ a C : ℝ, 0 < a ∧ 1 ≤ C ∧ ∀ {t : ℝ}, 1 ≤ t →
      a*t^M.rowDimension ≤ M.observationZ t ∧ M.observationZ t ≤ C*t^M.rowDimension := by
  let := M.finiteIndex
  let : Fintype M.sliceIndices := Fintype.ofFinite _
  obtain ⟨C,hC,hupper⟩ := M.observationZ_upper
  obtain ⟨K,hK,h⟩ := M.smoothGauge_upper
  refine ⟨Real.exp (-K),C,Real.exp_pos _,hC,fun {t} ht => ⟨?_,(hupper ht).2⟩⟩
  have ht₀ := zero_lt_one.trans_le ht
  have hf := M.fiberBall_finite M.zeroFiberOrigin ht₀.le
  have hcard := (M.fiberBallCount M.zeroFiberOrigin ht).1
  rw [Set.ncard_eq_toFinset_card _ hf] at hcard
  calc
    _ ≤ Real.exp (-K) * (hf.toFinset.card:ℝ) := mul_le_mul_of_nonneg_left hcard (Real.exp_pos _).le
    _ = ∑ _u ∈ hf.toFinset, Real.exp (-K) := by simp [mul_comm]
    _ ≤ ∑ u ∈ hf.toFinset, M.observationKernel t u := by
      apply sum_le_sum
      intro u hu
      have hd := hf.mem_toFinset.mp hu
      change M.gaugeDist (M.latticeReal u.val) (M.latticeReal 1) ≤ t at hd
      rw [M.latticeReal_one,gaugeDist,inv_one,mul_one] at hd
      apply Real.exp_monotone
      rw [neg_div,neg_le_neg_iff,div_le_iff₀ ht₀]
      exact (h _).trans (mul_le_mul_of_nonneg_left hd (zero_le_one.trans hK))
    _ ≤ _ := (hupper ht).1.sum_le_tsum _ (fun u _ => (M.observationKernel_pos t u).le)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- Counting the possible labels for a fixed row, or the possible rows for a
fixed label, gives one in either case. -/
structure RowObservation (R : Type*) where
  density : R → R → ℝ
  pos : ∀ r m, 0 < density r m
  labels : ∀ r, HasSum (density r) 1
  rows : ∀ m, HasSum (fun r => density r m) 1

theorem RowObservation.le_one {R : Type*} (P : RowObservation R) (r m : R) :
    P.density r m ≤ 1 :=
  ((P.labels r).summable.le_tsum m (fun x _ => (P.pos r x).le)).trans_eq (P.labels r).tsum_eq

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem countable_incidenceRow : Countable M.IncidenceRow := by
  let := M.finiteIndex
  let : Countable (M.Point ℤ) :=
    Function.Injective.countable (f := fun g : M.Point ℤ => g.coord) (fun _ _ h => Point.ext h)
  unfold IncidenceRow
  infer_instance

/-- Both the observed label and the physical row use the same bijection with
the fiber. This keeps the label type fixed when the column endpoint varies. -/
def observationChart (side : ProductTileSide) (c : ℤ) : M.IncidenceRow ≃ M.Slice c :=
  match side with
  | .P => M.sliceYX c
  | .S => M.sliceXY c

theorem observationChart_val (side : ProductTileSide) (c : ℤ) (r : M.IncidenceRow) :
    (M.observationChart side c r).val = M.productTilePoint side (r,c) := by
  cases side <;> rfl

def sliceDifference {c : ℤ} (r m : M.Slice c) : M.Slice (0:ℤ) :=
  ⟨r.val*m.val⁻¹,by simp [M.horizontalSum_mul,M.horizontalSum_inv,r.property,m.property]⟩

def sliceDifferenceLabels {c : ℤ} (r : M.Slice c) : M.Slice c ≃ M.Slice (0:ℤ) where
  toFun := M.sliceDifference r
  invFun h := ⟨h.val⁻¹*r.val,by simp [M.horizontalSum_mul,M.horizontalSum_inv,h.property,r.property]⟩
  left_inv m := by
    apply Subtype.ext
    change (r.val*m.val⁻¹)⁻¹*r.val = m.val
    group
  right_inv h := by
    apply Subtype.ext
    change r.val*(h.val⁻¹*r.val)⁻¹ = h.val
    group

def sliceDifferenceRows {c : ℤ} (m : M.Slice c) : M.Slice c ≃ M.Slice (0:ℤ) where
  toFun r := M.sliceDifference r m
  invFun h := ⟨h.val*m.val,by simp [M.horizontalSum_mul,h.property,m.property]⟩
  left_inv r := Subtype.ext (inv_mul_cancel_right r.val m.val)
  right_inv h := Subtype.ext (mul_inv_cancel_right h.val m.val)

theorem observationKernel_normalized {t : ℝ} (ht : 1 ≤ t) :
    HasSum (fun h => M.observationKernel t h / M.observationZ t) 1 := by
  have h : HasSum (M.observationKernel t) (M.observationZ t) :=
    (M.observationKernel_summable ht).hasSum
  simpa only [div_self (M.observationZ_pos ht).ne'] using h.div_const (M.observationZ t)

theorem observationKernel_reindex {t : ℝ} (ht : 1 ≤ t)
    (e : M.IncidenceRow ≃ M.Slice (0:ℤ)) :
    HasSum (fun x => M.observationKernel t (e x) / M.observationZ t) 1 :=
  (e.hasSum_iff (f := fun h => M.observationKernel t h / M.observationZ t)).mpr
    (M.observationKernel_normalized ht)

def observationLaw (side : ProductTileSide) (c : ℤ) {t : ℝ} (ht : 1 ≤ t) :
    RowObservation M.IncidenceRow where
  density r m := M.observationKernel t (M.sliceDifference (M.observationChart side c r)
      (M.observationChart side c m)) / M.observationZ t
  pos _ _ := div_pos (M.observationKernel_pos _ _) (M.observationZ_pos ht)
  labels r := M.observationKernel_reindex ht ((M.observationChart side c).trans
    (M.sliceDifferenceLabels (M.observationChart side c r)))
  rows m := M.observationKernel_reindex ht ((M.observationChart side c).trans
    (M.sliceDifferenceRows (M.observationChart side c m)))

theorem observationLaw_density (side : ProductTileSide) (c : ℤ) {t : ℝ} (ht : 1 ≤ t)
    (r m : M.IncidenceRow) :
    (M.observationLaw side c ht).density r m =
      Real.exp (-M.smoothGauge (M.matrixPoint side (r,c)*(M.matrixPoint side (m,c))⁻¹) / t) /
        M.observationZ t := by
  change Real.exp (-M.smoothGauge (M.latticeReal
    ((M.observationChart side c r).val*(M.observationChart side c m).val⁻¹)) / t) / _ = _
  rw [M.observationChart_val,M.observationChart_val,M.latticeReal_mul]
  have hinv (x : M.Point ℤ) : M.latticeReal x⁻¹ = (M.latticeReal x)⁻¹ :=
    map_inv (M.coefficientHom (Int.castRingHom ℝ)) x
  rw [hinv]
  rfl

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical

namespace NilpotentActions.RowObservation

variable {R : Type*} (P : ℕ → RowObservation R)

def historyWeight (n : ℕ) (r : R) (m : Fin n → R) : ℝ :=
  ∏ j : Fin n, (P j).density r (m j)

theorem historyWeight_pos (n : ℕ) (r : R) (m : Fin n → R) : 0 < historyWeight P n r m :=
  prod_pos fun _ _ => (P _).pos _ _

theorem historyWeight_le_one (n : ℕ) (r : R) (m : Fin n → R) : historyWeight P n r m ≤ 1 :=
  prod_le_one₀ (fun _ _ => ((P _).pos _ _).le) fun _ _ => (P _).le_one _ _

theorem historyWeight_succ (n : ℕ) (r : R) (m : Fin (n+1) → R) :
    historyWeight P (n+1) r m = historyWeight P n r (fun j => m j.castSucc) *
      (P n).density r (m (Fin.last n)) := by
  unfold historyWeight
  rw [Fin.prod_univ_castSucc]
  rfl

theorem historyWeight_snoc (n : ℕ) (r : R) (m : Fin n → R) (l : R) :
    historyWeight P (n+1) r (Fin.snoc m l) = historyWeight P n r m * (P n).density r l := by
  simp [historyWeight_succ]

theorem historyWeight_append (n k : ℕ) (r : R) (m : Fin n → R) (x : Fin k → R) :
    historyWeight P (n+k) r (Fin.append m x) =
      historyWeight P n r m * historyWeight (fun j => P (n+j)) k r x := by
  unfold historyWeight
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd]

theorem historyWeight_labels (n : ℕ) (r : R) : HasSum (historyWeight P n r) 1 := by
  induction n with
  | zero =>
    have h := hasSum_unique (historyWeight P 0 r)
    simpa [historyWeight] using h
  | succ n ih =>
    let e := Fin.snocEquiv (fun _ : Fin (n+1) => R)
    apply e.hasSum_iff.mp
    have hm := ((P n).labels r).mul ih
      (((P n).labels r).summable.mul_of_nonneg ih.summable (fun m => ((P n).pos r m).le)
        (fun x => (historyWeight_pos P n r x).le))
    have he : historyWeight P (n+1) r ∘ e =
        fun z => (P n).density r z.1 * historyWeight P n r z.2 := by
      funext z
      change historyWeight P (n+1) r (Fin.snoc z.2 z.1) = _
      rw [historyWeight_snoc,mul_comm]
    rw [he]
    simpa only [one_mul] using hm

def historyMass {n : ℕ} (m : Fin n → R) : ℝ := ∑' r, historyWeight P n r m

def posterior {n : ℕ} (m : Fin n → R) (r : R) : ℝ :=
  historyWeight P n r m / historyMass P m

theorem historyWeight_summable {n : ℕ} (m : Fin (n+1) → R) :
    Summable (fun r => historyWeight P (n+1) r m) := by
  refine ((P n).rows (m (Fin.last n))).summable.of_nonneg_of_le
    (fun r => (historyWeight_pos P _ r m).le) ?_
  intro r
  rw [historyWeight_succ]
  exact mul_le_of_le_one_left ((P n).pos _ _).le (historyWeight_le_one _ _ _ _)

theorem historyMass_pos {n : ℕ} (m : Fin (n+1) → R) : 0 < historyMass P m :=
  (historyWeight_pos P _ (m (Fin.last n)) m).trans_le
    ((historyWeight_summable P m).le_tsum _ (fun r _ => (historyWeight_pos P _ r m).le))

theorem historyMass_le_one {n : ℕ} (m : Fin (n+1) → R) : historyMass P m ≤ 1 := by
  have h := (P n).rows (m (Fin.last n))
  refine ((historyWeight_summable P m).tsum_le_tsum ?_ h.summable).trans_eq h.tsum_eq
  intro r
  rw [historyWeight_succ]
  exact mul_le_of_le_one_left ((P n).pos _ _).le (historyWeight_le_one _ _ _ _)

theorem posterior_pos {n : ℕ} (m : Fin (n+1) → R) (r : R) : 0 < posterior P m r :=
  div_pos (historyWeight_pos P _ _ _) (historyMass_pos P m)

theorem posterior_hasSum {n : ℕ} (m : Fin (n+1) → R) : HasSum (posterior P m) 1 := by
  have h : HasSum (fun r => historyWeight P (n+1) r m) (historyMass P m) :=
    (historyWeight_summable P m).hasSum
  have h' := h.div_const (historyMass P m)
  rw [div_self (historyMass_pos P m).ne'] at h'
  exact h'

/-- Summing the history mass over all previous labels while keeping the last
one fixed gives one. There is no normalization over the physical row space. -/
theorem historyMass_fixed_last (n : ℕ) (l : R) :
    HasSum (fun m : Fin n → R => historyMass P (n := n+1) (Fin.snoc m l)) 1 := by
  let F := fun z : R × (Fin n → R) => historyWeight P (n+1) z.1 (Fin.snoc z.2 l)
  have hrow (r : R) : HasSum (fun m => F (r,m)) ((P n).density r l) := by
    simpa only [F,historyWeight_snoc,one_mul] using
      (historyWeight_labels P n r).mul_right ((P n).density r l)
  have hs : Summable F := by
    have hpos : 0 ≤ F := fun _ => (historyWeight_pos P _ _ _).le
    refine (summable_prod_of_nonneg hpos).mpr ⟨fun r => (hrow r).summable,?_⟩
    simp_rw [(hrow _).tsum_eq]
    exact ((P n).rows l).summable
  have htotal : (∑' z, F z) = 1 := by
    rw [hs.tsum_prod]
    simp_rw [(hrow _).tsum_eq]
    exact ((P n).rows l).tsum_eq
  have ht : HasSum F 1 := htotal ▸ hs.hasSum
  exact ((Equiv.prodComm _ _).hasSum_iff.mpr ht).prod_fiberwise
    (fun m => (historyWeight_summable P (n := n) (Fin.snoc m l)).hasSum)

end NilpotentActions.RowObservation

namespace NilpotentActions.GradedModel
open RowObservation

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def observationSequence (side : ProductTileSide) (c : ℕ → ℤ) {t : ℕ → ℝ}
    (ht : ∀ j, 1 ≤ t j) : ℕ → RowObservation M.IncidenceRow :=
  fun j => M.observationLaw side (c j) (ht j)

/-- The endpoint and scale sequences are arbitrary, so the formula applies to
every ancestor path and both orders of the two horizontal axes. -/
theorem rowHistoryMass (side : ProductTileSide) (c : ℕ → ℤ) {t : ℕ → ℝ}
    (ht : ∀ j, 1 ≤ t j) (n : ℕ) :
    let P := M.observationSequence side c ht
    (∀ r, HasSum (historyWeight P (n+1) r) 1) ∧
    (∀ m : Fin (n+1) → M.IncidenceRow, 0 < historyMass P m ∧ historyMass P m ≤ 1 ∧
      HasSum (fun r => historyWeight P (n+1) r m) (historyMass P m) ∧
      HasSum (posterior P m) 1) ∧
    (∀ l, HasSum (fun m : Fin n → M.IncidenceRow =>
      historyMass P (n := n+1) (Fin.snoc m l)) 1) := by
  intro P
  exact ⟨historyWeight_labels P _,fun m => ⟨historyMass_pos P m,historyMass_le_one P m,
    (historyWeight_summable P m).hasSum,posterior_hasSum P m⟩,historyMass_fixed_last P n⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
namespace NilpotentActions

/-- The right endpoint of the path here is the finest level under consideration.
Only containment of this endpoint in each ancestor and the scale ratios are used. -/
structure ObservationAncestors (c : ℕ → ℤ) (t : ℕ → ℝ) (L : ℝ) (k : ℕ) : Prop where
  endpoint : ∀ j ≤ k, |(c k:ℝ) - c j| ≤ t j
  scale : ∀ j ≤ k, t k ≤ (L⁻¹)^(k-j) * t j

namespace RowObservation

theorem historyWeight_log_ratio {R : Type*} (P : ℕ → RowObservation R) (n : ℕ)
    (r' r : R) (m : Fin n → R) :
    Real.log (historyWeight P n r' m / historyWeight P n r m) =
      ∑ j : Fin n, Real.log ((P j).density r' (m j) / (P j).density r (m j)) := by
  unfold historyWeight
  rw [← Finset.prod_div_distrib,Real.log_prod]
  exact fun j _ => (div_pos ((P j).pos _ _) ((P j).pos _ _)).ne'

end RowObservation

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def observationDistance (side : ProductTileSide) (c : ℤ) (r m : M.IncidenceRow) : ℝ :=
  M.gaugeDist (M.matrixPoint side (r,c)) (M.matrixPoint side (m,c))

theorem observationDistance_nonneg (side : ProductTileSide) (c : ℤ) (r m : M.IncidenceRow) :
    0 ≤ M.observationDistance side c r m := M.gauge_nonneg _

theorem observationDistance_symm (side : ProductTileSide) (c : ℤ) (r m : M.IncidenceRow) :
    M.observationDistance side c r m = M.observationDistance side c m r := M.gaugeDist_symm _ _

theorem observationLaw_log_ratio (side : ProductTileSide) (c : ℤ) {t : ℝ} (ht : 1 ≤ t)
    (r' r m : M.IncidenceRow) :
    let g := fun u => M.matrixPoint side (u,c) * (M.matrixPoint side (m,c))⁻¹
    Real.log ((M.observationLaw side c ht).density r' m /
      (M.observationLaw side c ht).density r m) =
      (M.smoothGauge (g r) - M.smoothGauge (g r')) / t := by
  intro g
  rw [M.observationLaw_density,M.observationLaw_density,
    div_div_div_cancel_right₀ (M.observationZ_pos ht).ne',← Real.exp_sub,Real.log_exp]
  dsimp only [g]
  ring

theorem observationLaw_last_ratio (side : ProductTileSide) (c : ℤ) {t : ℝ} (ht : 1 ≤ t)
    (r m : M.IncidenceRow) :
    Real.log ((M.observationLaw side c ht).density r m /
      (M.observationLaw side c ht).density m m) =
      -M.smoothGauge (M.matrixPoint side (r,c)*(M.matrixPoint side (m,c))⁻¹) / t := by
  rw [M.observationLaw_log_ratio]
  simp only [mul_inv_cancel,M.smoothGauge_one,zero_sub]

theorem observationLaw_log_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (side : ProductTileSide) (c : ℤ) {t : ℝ} (ht : 1 ≤ t)
      (r' r m : M.IncidenceRow),
      |Real.log ((M.observationLaw side c ht).density r' m /
        (M.observationLaw side c ht).density r m)| ≤
          C * (M.observationDistance side c r' r / t) := by
  obtain ⟨C,hC,h⟩ := M.smoothGauge_difference
  refine ⟨C,hC,?_⟩
  intro side c t ht r' r m
  let x := M.matrixPoint side (r,c)
  let y := M.matrixPoint side (r',c)
  let z := M.matrixPoint side (m,c)
  have ha := h (y*x⁻¹) (x*z⁻¹)
  rw [show y*x⁻¹*(x*z⁻¹) = y*z⁻¹ by group,abs_sub_comm] at ha
  rw [M.observationLaw_log_ratio]
  dsimp only
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le ht),← mul_div_assoc]
  exact div_le_div_of_nonneg_right ha (zero_le_one.trans ht)

private theorem scaled_conjugate (a x y : M.Point ℝ) {t : ℝ} (ht : 0 < t) :
    M.gaugeDist (a*x) (a*y) / t =
      M.gauge (M.dilate t⁻¹ a * M.dilate t⁻¹ (x*y⁻¹) * (M.dilate t⁻¹ a)⁻¹) := by
  have hm : M.dilate t⁻¹ (a*(x*y⁻¹)*a⁻¹) =
      M.dilate t⁻¹ a * M.dilate t⁻¹ (x*y⁻¹) * (M.dilate t⁻¹ a)⁻¹ := by
    change M.dilationHom t⁻¹ (a*(x*y⁻¹)*a⁻¹) = _
    rw [map_mul,map_mul,map_inv]
    rfl
  rw [← hm,M.gauge_dilate (inv_pos.mpr ht),gaugeDist,div_eq_inv_mul,
    show a*x*(a*y)⁻¹ = a*(x*y⁻¹)*a⁻¹ by group]

variable [M.AxisLaws]

theorem observationChart_shift (side : ProductTileSide) (c b : ℤ) :
    ∃ a : M.Point ℝ, M.gauge a = |(c:ℝ)-b| ∧ ∀ r : M.IncidenceRow,
      M.matrixPoint side (r,b) = a * M.matrixPoint side (r,c) := by
  cases side with
  | P =>
    refine ⟨M.latticeReal (M.yAxis (c-b)),?_,?_⟩
    · change M.gauge (M.coeffMap (Int.castRingHom ℝ) (M.coordinateAxis M.yIndex (c-b))) = _
      rw [M.coeffMap_coordinateAxis,M.gauge_coordinateAxis _ M.yWeight]
      simp
    · rintro ⟨x,u⟩
      change M.latticeReal ((M.sliceYX b (x,u)).val) = _ * M.latticeReal ((M.sliceYX c (x,u)).val)
      rw [M.sliceYX_left_shift x (-x-c) b u,show -(x+(-x-c)+b) = c-b by ring,M.latticeReal_mul]
      rfl
  | S =>
    refine ⟨M.latticeReal (M.xAxis (c-b)),?_,?_⟩
    · change M.gauge (M.coeffMap (Int.castRingHom ℝ) (M.coordinateAxis M.xIndex (c-b))) = _
      rw [M.coeffMap_coordinateAxis,M.gauge_coordinateAxis _ M.xWeight]
      simp
    · rintro ⟨y,u⟩
      change M.latticeReal ((M.sliceXY b (y,u)).val) = _ * M.latticeReal ((M.sliceXY c (y,u)).val)
      rw [M.sliceXY_left_shift (-y-c) y b u,show -(-y-c+y+b) = c-b by ring,M.latticeReal_mul]
      rfl

/-- The displacement is measured at endpoint `c`, while the observation density
uses an earlier endpoint `b` in a column of length `t`. -/
theorem ancestorObservationLog :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (side : ProductTileSide) (c b : ℤ) {t : ℝ} (ht : 1 ≤ t)
      (r' r m : M.IncidenceRow) (δ : ℝ), |(c:ℝ)-b| ≤ t →
      M.observationDistance side c r' r ≤ δ*t →
      |Real.log ((M.observationLaw side b ht).density r' m /
        (M.observationLaw side b ht).density r m)| ≤ C * (δ + δ^((d:ℝ)⁻¹)) := by
  obtain ⟨A,hA,hlog⟩ := M.observationLaw_log_bound
  obtain ⟨B,hB,hconj⟩ := M.gauge_conjugate 1
  refine ⟨A*B,one_le_mul_of_one_le_of_one_le hA hB,?_⟩
  intro side c b t ht r' r m δ hb hd
  obtain ⟨a,ha,hshift⟩ := M.observationChart_shift side c b
  have ht₀ := zero_lt_one.trans_le ht
  refine (hlog side b ht r' r m).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hA)
  rw [observationDistance,hshift,hshift,M.scaled_conjugate _ _ _ ht₀]
  apply hconj
  · rw [M.gauge_dilate (inv_pos.mpr ht₀),← div_eq_inv_mul,div_le_one ht₀,ha]
    exact hb
  · rw [M.gauge_dilate (inv_pos.mpr ht₀),← div_eq_inv_mul,div_le_iff₀ ht₀]
    exact hd

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

private theorem history_geometric_sum {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    let δ := fun j : Fin n => x * (1/2:ℝ)^(n-1-j.val)
    (∑ j : Fin n, (δ j + (δ j)^a)) ≤ (1-(1/2:ℝ)^a)⁻¹ * (x + x^a) := by
  intro δ
  let q := (1/2:ℝ)^a
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have hq₂ : (1/2:ℝ) ≤ q := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/2) (by norm_num) ha₁
  have hsum : (∑ j : Fin n, q^(n-1-j.val)) ≤ (1-q)⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range (fun j => q^(n-1-j)),sum_range_reflect (fun j => q^j)]
    exact ((summable_geometric_of_lt_one hq hq').sum_le_tsum _ (fun j _ =>
      pow_nonneg hq j)).trans_eq (tsum_geometric_of_lt_one hq hq')
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum
    (add_nonneg hx (Real.rpow_nonneg hx a)))
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  have he : (δ j)^a = x^a * q^(n-1-j.val) := by
    unfold δ q
    rw [Real.mul_rpow hx (by positivity),
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2),mul_comm ((n-1-j.val:ℕ):ℝ)]
  rw [he,mul_comm _ (x+x^a),add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hq₂ _) hx) le_rfl

private theorem abs_sub_one_le_log_bound {x A : ℝ} (hx : 0 < x) (hA : 0 ≤ A)
    (h : |Real.log x| ≤ A) :
    |x - 1| ≤ Real.exp A * |Real.log x| := by
  have hlow := Real.add_one_le_exp (Real.log x)
  rw [Real.exp_log hx] at hlow
  have hu := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-Real.log x)) hx.le
  rw [Real.exp_neg,Real.exp_log hx,inv_mul_cancel₀ hx.ne'] at hu
  have hxA : x ≤ Real.exp A := (Real.exp_log hx).symm.trans_le
    (Real.exp_le_exp.mpr ((le_abs_self _).trans h))
  apply abs_le.mpr
  constructor
  · have h₁ := le_mul_of_one_le_left (abs_nonneg (Real.log x)) (Real.one_le_exp hA)
    linarith only [h₁,hlow,neg_le_abs (Real.log x)]
  · have h₂ := (mul_le_mul_of_nonneg_left (le_abs_self (Real.log x)) hx.le).trans
      (mul_le_mul_of_nonneg_right hxA (abs_nonneg _))
    linarith only [hu,h₂]

namespace GradedModel
open RowObservation
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- Prefix stability before exponentiation. Here `n` is the number of labels
retained, so this includes the empty prefix when `n = 0`. -/
theorem historyLogRatio :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (side : ProductTileSide) (c : ℕ → ℤ) {t : ℕ → ℝ}
      (ht : ∀ j, 1 ≤ t j) {L : ℝ}, 2 ≤ L → ∀ (k h n : ℕ), n+h = k+1 →
      ObservationAncestors c t L k → ∀ (r r' : M.IncidenceRow) (m : Fin n → M.IncidenceRow)
        (R : ℝ), M.observationDistance side (c k) r r' ≤ R*t k →
      let P := M.observationSequence side c ht
      let x := R*(L⁻¹)^h
      |Real.log (historyWeight P n r' m / historyWeight P n r m)| ≤ C * (x+x^((d:ℝ)⁻¹)) := by
  obtain ⟨A,hA,hlog⟩ := M.ancestorObservationLog
  let a := (d:ℝ)⁻¹
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast (M.positive M.xIndex).trans_le (M.bound M.xIndex)
  have ha : 0 < a := inv_pos.mpr (zero_lt_one.trans_le hd)
  have ha₁ : a ≤ 1 := inv_le_one_of_one_le₀ hd
  let B := (1-(1/2:ℝ)^a)⁻¹
  have hB : 1 ≤ B := (one_le_inv₀ (sub_pos.mpr
    (Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) ha))).mpr
      (sub_le_self _ (Real.rpow_nonneg (by norm_num) _))
  refine ⟨A*B,one_le_mul_of_one_le_of_one_le hA hB,?_⟩
  intro side c t ht L hL k h n hn hpath r r' m R hR P x
  have ht₀ (j) := zero_lt_one.trans_le (ht j)
  have hR₀ : 0 ≤ R := nonneg_of_mul_nonneg_left
    ((M.observationDistance_nonneg _ _ _ _).trans hR) (ht₀ k)
  have hL₀ : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hx : 0 ≤ x := by unfold x; positivity
  let δ := fun j : Fin n => x * (1/2:ℝ)^(n-1-j.val)
  have hscale (j : Fin n) : R*t k ≤ δ j * t j := by
    have hjk : j.val ≤ k := by omega
    have he : k-j.val = h+(n-1-j.val) := by omega
    have hi : L⁻¹ ≤ (1/2:ℝ) := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hL
    calc
      _ ≤ R*((L⁻¹)^(k-j.val) * t j) := mul_le_mul_of_nonneg_left (hpath.scale j hjk) hR₀
      _ = x*(L⁻¹)^(n-1-j.val)*t j := by rw [he,pow_add]; unfold x; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_nonneg.mpr hL₀.le) hi _) hx) (ht₀ j).le
  rw [historyWeight_log_ratio]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j : Fin n, A*(δ j+(δ j)^a) := by
      apply sum_le_sum
      intro j _
      apply hlog side (c k) (c j) (ht j) r' r (m j) (δ j) (hpath.endpoint j (by omega))
      rw [M.observationDistance_symm]
      exact hR.trans (hscale j)
    _ ≤ _ := by
      rw [← mul_sum,mul_assoc]
      exact mul_le_mul_of_nonneg_left (history_geometric_sum ha ha₁ hx n) (zero_le_one.trans hA)

theorem historyRatio :
    ∃ C : ℝ, 0 < C ∧ ∀ (side : ProductTileSide) (c : ℕ → ℤ) {t : ℕ → ℝ}
      (ht : ∀ j, 1 ≤ t j) {L : ℝ}, 2 ≤ L → ∀ (k h : ℕ), h ≤ k →
      ObservationAncestors c t L k → ∀ (r r' : M.IncidenceRow)
        (m : Fin (k-h+1) → M.IncidenceRow) (R : ℝ),
      M.observationDistance side (c k) r r' ≤ R*t k → R*(L⁻¹)^h ≤ 1 →
      let P := M.observationSequence side c ht
      |historyWeight P (k-h+1) r' m / historyWeight P (k-h+1) r m - 1| ≤
        C * (R*(L⁻¹)^h)^((d:ℝ)⁻¹) := by
  obtain ⟨B,hB,hlog⟩ := M.historyLogRatio
  have hB₀ := zero_lt_one.trans_le hB
  refine ⟨Real.exp (2*B)*(2*B),by positivity,?_⟩
  intro side c t ht L hL k h hh hpath r r' m R hR hx P
  let x := R*(L⁻¹)^h
  let q := historyWeight P (k-h+1) r' m / historyWeight P (k-h+1) r m
  have hq : 0 < q := div_pos (historyWeight_pos P _ _ _) (historyWeight_pos P _ _ _)
  have hR₀ : 0 ≤ R := nonneg_of_mul_nonneg_left
    ((M.observationDistance_nonneg _ _ _ _).trans hR) (zero_lt_one.trans_le (ht k))
  have hx₀ : 0 ≤ x := by unfold x; positivity
  have hd := (M.positive M.xIndex).trans_le (M.bound M.xIndex)
  have hroot := Real.rpow_nonneg hx₀ ((d:ℝ)⁻¹)
  have hroot₁ := Real.rpow_le_one hx₀ hx (inv_nonneg.mpr (Nat.cast_nonneg d))
  have hx' : x ≤ x^((d:ℝ)⁻¹) := (Real.rpow_inv_natCast_pow hx₀ hd.ne').symm.trans_le
    ((pow_le_pow_of_le_one hroot hroot₁ hd).trans_eq (pow_one _))
  have hq' : |Real.log q| ≤ (2*B)*x^((d:ℝ)⁻¹) := by
    refine (hlog side c ht hL k h (k-h+1) (by omega) hpath r r' m R hR).trans ?_
    rw [mul_assoc,mul_left_comm 2,two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hx' le_rfl) hB₀.le
  have hfull := hq'.trans (mul_le_of_le_one_right (by positivity) hroot₁)
  refine (abs_sub_one_le_log_bound hq (by positivity) hfull).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hq' (Real.exp_pos _).le

end GradedModel
end NilpotentActions
end

noncomputable section
namespace NilpotentActions.GradedModel
open RowObservation

private theorem earlier_history_small {d : ℕ} (hd : 0 < d) {C L R : ℝ}
    (hC : 1 ≤ C) (hL : (4*C)^d ≤ L) (hR : 0 ≤ R) :
    C * (R*L⁻¹ + (R*L⁻¹)^((d:ℝ)⁻¹)) ≤ (R+1)/2 := by
  have hC₀ := zero_lt_one.trans_le hC
  have hp : 1 ≤ 4*C := by linarith
  have hL' : 4*C ≤ L := (pow_one _).symm.trans_le ((pow_le_pow_right₀ hp hd).trans hL)
  have hL₀ := (zero_lt_one.trans_le hp).trans_le hL'
  have h₁ := inv_anti₀ (zero_lt_one.trans_le hp) hL'
  have h₂ : (L⁻¹)^((d:ℝ)⁻¹) ≤ (4*C)⁻¹ := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (inv_nonneg.mpr hL₀.le) _)
      (by positivity) hd.ne').mp
    rw [Real.rpow_inv_natCast_pow (inv_nonneg.mpr hL₀.le) hd.ne',inv_pow]
    exact inv_anti₀ (by positivity) hL
  have hr : R^((d:ℝ)⁻¹) ≤ R+1 := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hR _) (by positivity) hd.ne').mp
    rw [Real.rpow_inv_natCast_pow hR hd.ne']
    exact (le_add_of_nonneg_right zero_le_one).trans
      ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith) hd))
  rw [Real.mul_rpow hR (inv_nonneg.mpr hL₀.le)]
  calc
    _ ≤ C * ((R+1)*(4*C)⁻¹ + (R+1)*(4*C)⁻¹) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul (le_add_of_nonneg_right zero_le_one) h₁ (by positivity) (by positivity))
        (mul_le_mul hr h₂ (by positivity) (by positivity))) hC₀.le
    _ = _ := by field_simp; ring

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- The last label contributes at most `-R` to the log ratio. The earlier
observations cost at most `(R+1)/2` once the scale ratio is sufficiently large. -/
theorem historyLocalLog :
    ∃ L₀ K : ℝ, 2 ≤ L₀ ∧ 1 ≤ K ∧ ∀ (side : ProductTileSide) (c : ℕ → ℤ) {t : ℕ → ℝ}
      (ht : ∀ j, 1 ≤ t j) {L : ℝ}, L₀ ≤ L → ∀ k, ObservationAncestors c t L k →
      ∀ (m : Fin (k+1) → M.IncidenceRow) (r : M.IncidenceRow),
      let P := M.observationSequence side c ht
      let u := m (Fin.last k)
      let R := M.observationDistance side (c k) r u / t k
      let q := historyWeight P (k+1) r m / historyWeight P (k+1) u m
      (-K)*(R+1) ≤ Real.log q ∧ Real.log q ≤ 1 + (-(1/2:ℝ))*R := by
  obtain ⟨C,hC,hist⟩ := M.historyLogRatio
  obtain ⟨B,hB,hupper⟩ := M.smoothGauge_upper
  refine ⟨max 2 ((4*C)^d),B+1,le_max_left _ _,by linarith,?_⟩
  intro side c t ht L hL k hpath m r P u R q
  have hL₂ := (le_max_left _ _).trans hL
  have ht₀ := zero_lt_one.trans_le (ht k)
  have hR : 0 ≤ R := div_nonneg (M.observationDistance_nonneg _ _ _ _) ht₀.le
  let m' := fun j : Fin k => m j.castSucc
  let w := historyWeight P k r m' / historyWeight P k u m'
  let p := (P k).density r u / (P k).density u u
  have hw : 0 < w := div_pos (historyWeight_pos P _ _ _) (historyWeight_pos P _ _ _)
  have hp : 0 < p := div_pos ((P k).pos _ _) ((P k).pos _ _)
  have hd := (M.positive M.xIndex).trans_le (M.bound M.xIndex)
  have hdist : M.observationDistance side (c k) u r ≤ R*t k := by
    rw [M.observationDistance_symm]
    exact (div_le_iff₀ ht₀).mp le_rfl
  have he : |Real.log w| ≤ (R+1)/2 := by
    have hb := hist side c ht hL₂ k 1 k rfl hpath u r m' R hdist
    simp only [pow_one] at hb
    exact hb.trans (earlier_history_small hd hC ((le_max_right _ _).trans hL) hR)
  have hl : -(B*R) ≤ Real.log p ∧ Real.log p ≤ -R := by
    change -(B*R) ≤ Real.log ((M.observationLaw side (c k) (ht k)).density r u /
        (M.observationLaw side (c k) (ht k)).density u u) ∧
      Real.log ((M.observationLaw side (c k) (ht k)).density r u /
        (M.observationLaw side (c k) (ht k)).density u u) ≤ -R
    rw [M.observationLaw_last_ratio,neg_div,neg_le_neg_iff,neg_le_neg_iff]
    unfold R
    rw [← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right (hupper _) ht₀.le,
      div_le_div_of_nonneg_right (M.gauge_le_smoothGauge _) ht₀.le⟩
  have hq : q = w*p := by
    unfold q w p m' u
    rw [historyWeight_succ,historyWeight_succ,div_mul_div_comm]
  rw [hq,Real.log_mul hw.ne' hp.ne']
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  constructor
  · linarith only [h₁,hl.1,hR,hB]
  · linarith only [h₂,hl.2]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel
open RowObservation

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- Integrate the two pointwise bounds for a positive likelihood ratio.
The lower estimate uses only the ball of radius `t` about the last label. -/
theorem observationRatioSum {K : ℝ} (hK : 1 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ (side : ProductTileSide) (c : ℤ) {t : ℝ}, 1 ≤ t →
      ∀ (u : M.IncidenceRow) (q : M.IncidenceRow → ℝ), Summable q → (∀ r, 0 < q r) →
      (∀ r, let R := M.observationDistance side c r u / t
            (-K)*(R+1) ≤ Real.log (q r) ∧ Real.log (q r) ≤ 1 + (-(1/2:ℝ))*R) →
      Real.exp (-K*2) * t^M.rowDimension ≤ (∑' r, q r) ∧
        (∑' r, q r) ≤ B * t^M.rowDimension := by
  let := M.finiteIndex
  let : Fintype M.sliceIndices := Fintype.ofFinite _
  obtain ⟨A,hA,hshell⟩ := M.fiberExponentialSum (by norm_num : (0:ℝ) < 1/2)
  refine ⟨A*Real.exp 1,mul_pos (zero_lt_one.trans_le hA) (Real.exp_pos _),?_⟩
  intro side c t ht u q hq hpos hlog
  let e := M.observationChart side c
  let f := q ∘ e.symm
  let D := fun h : M.Slice c => M.gaugeDist (M.latticeReal h.val) (M.latticeReal (e u).val)
  have he (h : M.Slice c) : M.observationDistance side c (e.symm h) u = D h := by
    unfold observationDistance matrixPoint
    rw [← M.observationChart_val,← M.observationChart_val]
    change M.gaugeDist (M.latticeReal (e (e.symm h)).val) _ = _
    rw [e.apply_symm_apply]
  have hf : Summable f := e.symm.summable_iff.mpr hq
  have hfpos (h : M.Slice c) : 0 < f h := hpos _
  have hflog (h : M.Slice c) : -K*(D h/t+1) ≤ Real.log (f h) ∧
      Real.log (f h) ≤ 1+ (-(1/2:ℝ))*(D h/t) := by
    rw [← he]
    exact hlog (e.symm h)
  have ht₀ := zero_lt_one.trans_le ht
  rw [← e.symm.tsum_eq q]
  change Real.exp (-K*2) * t^M.rowDimension ≤ (∑' h, f h) ∧
    (∑' h, f h) ≤ A*Real.exp 1*t^M.rowDimension
  constructor
  · have hfin := M.fiberBall_finite (e u) ht₀.le
    have hcard := (M.fiberBallCount (e u) ht).1
    rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
    calc
      _ ≤ Real.exp (-K*2) * (hfin.toFinset.card:ℝ) :=
        mul_le_mul_of_nonneg_left hcard (Real.exp_pos _).le
      _ = ∑ _h ∈ hfin.toFinset, Real.exp (-K*2) := by simp [mul_comm]
      _ ≤ ∑ h ∈ hfin.toFinset, f h := by
        apply sum_le_sum
        intro h hh
        have hd : D h/t ≤ 1 := (div_le_one ht₀).mpr (hfin.mem_toFinset.mp hh)
        apply (Real.le_log_iff_exp_le (hfpos h)).mp
        exact (mul_le_mul_of_nonpos_left (by linarith : D h/t+1 ≤ 2)
          (by linarith : -K ≤ 0)).trans (hflog h).1
      _ ≤ _ := hf.sum_le_tsum _ (fun h _ => (hfpos h).le)
  · have hb (h : M.Slice c) : f h / Real.exp 1 ≤ Real.exp (-(1/2:ℝ)*(D h/t)) := by
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      rw [mul_comm,← Real.exp_add]
      exact (Real.log_le_iff_le_exp (hfpos h)).mp (hflog h).2
    have hu := (hshell (e u) ht (fun h => f h/Real.exp 1)
      (fun h => div_nonneg (hfpos h).le (Real.exp_pos _).le) hb).2
    rw [tsum_div_const,div_le_iff₀ (Real.exp_pos _),mul_right_comm] at hu
    exact hu

variable [M.AxisLaws]

theorem historyMass_compare :
    ∃ L₀ K B : ℝ, 2 ≤ L₀ ∧ 1 ≤ K ∧ 0 < B ∧
    ∀ (side : ProductTileSide) (c : ℕ → ℤ) {t : ℕ → ℝ} (ht : ∀ j, 1 ≤ t j) {L : ℝ},
      L₀ ≤ L → ∀ k, ObservationAncestors c t L k → ∀ (m : Fin (k+1) → M.IncidenceRow),
      let P := M.observationSequence side c ht
      let u := m (Fin.last k)
      let W := fun r => historyWeight P (k+1) r m
      (Real.exp (-K*2) * (t k)^M.rowDimension * W u ≤ historyMass P m ∧
        historyMass P m ≤ B * (t k)^M.rowDimension * W u) ∧
      ∀ r, let R := M.observationDistance side (c k) r u / t k
           (-K)*(R+1) ≤ Real.log (W r/W u) ∧ Real.log (W r/W u) ≤ 1 + (-(1/2:ℝ))*R := by
  obtain ⟨L₀,K,hL₀,hK,hlog⟩ := M.historyLocalLog
  obtain ⟨B,hB,hbound⟩ := M.observationRatioSum hK
  refine ⟨L₀,K,B,hL₀,hK,hB,?_⟩
  intro side c t ht L hL k hpath m P u W
  have he := hlog side c ht hL k hpath m
  have hw (r) : 0 < W r := historyWeight_pos P _ _ _
  have h := hbound side (c k) (ht k) u (fun r => W r / W u)
    ((historyWeight_summable P m).div_const (W u)) (fun r => div_pos (hw r) (hw u)) he
  rw [tsum_div_const,le_div_iff₀ (hw u),div_le_iff₀ (hw u)] at h
  exact ⟨h,he⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
namespace NilpotentActions.RowObservation

variable {R : Type*} (P : ℕ → RowObservation R) {n : ℕ}

theorem historyMass_positive (hn : 0 < n) (m : Fin n → R) : 0 < historyMass P m := by
  cases n with
  | zero => omega
  | succ n => exact historyMass_pos P m

theorem historyWeight_hasSum (hn : 0 < n) (m : Fin n → R) :
    HasSum (fun r => historyWeight P n r m) (historyMass P m) := by
  cases n with
  | zero => omega
  | succ n => exact (historyWeight_summable P m).hasSum

/-- Once the physical row is fixed, the next labels sum out independently of the prefix. -/
theorem historyWeight_marginal (m : Fin n → R) (k : ℕ) (r : R) :
    HasSum (fun x : Fin k → R => historyWeight P (n+k) r (Fin.append m x))
      (historyWeight P n r m) := by
  simpa only [historyWeight_append,mul_one] using
    (historyWeight_labels (fun j => P (n+j)) k r).mul_left (historyWeight P n r m)

theorem historyWeight_descendant (Q : ℕ → RowObservation R) (h : ∀ i < n, P i = Q i)
    (m : Fin n → R) (k : ℕ) (r : R) :
    HasSum (fun x : Fin k → R => historyWeight Q (n+k) r (Fin.append m x))
      (historyWeight P n r m) := by
  have he : historyWeight P n r m = historyWeight Q n r m :=
    prod_congr rfl (fun i _ => by rw [h i i.isLt])
  rw [he]
  exact historyWeight_marginal Q m k r

theorem historyJoint_hasSum (hn : 0 < n) (m : Fin n → R) (k : ℕ) :
    HasSum (fun z : R × (Fin k → R) => historyWeight P (n+k) z.1 (Fin.append m z.2))
      (historyMass P m) := by
  let F := fun z : R × (Fin k → R) => historyWeight P (n+k) z.1 (Fin.append m z.2)
  have hrow (r : R) : HasSum (fun x => F (r,x)) (historyWeight P n r m) :=
    historyWeight_marginal P m k r
  have hs : Summable F := by
    have hpos : 0 ≤ F := fun _ => (historyWeight_pos P _ _ _).le
    refine (summable_prod_of_nonneg hpos).mpr ⟨fun r => (hrow r).summable,?_⟩
    simp_rw [(hrow _).tsum_eq]
    exact (historyWeight_hasSum P hn m).summable
  apply hs.hasSum_iff.mpr
  rw [hs.tsum_prod]
  exact tsum_congr fun r => (hrow r).tsum_eq

theorem historyMass_marginal (hn : 0 < n) (m : Fin n → R) (k : ℕ) :
    HasSum (fun x : Fin k → R => historyMass P (Fin.append m x)) (historyMass P m) := by
  have h := historyJoint_hasSum P hn m k
  have hs := (Equiv.prodComm _ _).hasSum_iff.mpr h
  exact hs.prod_fiberwise (fun x => historyWeight_hasSum P (show 0 < n+k by omega) (Fin.append m x))

/-- Conditional law of the row and all `k` later labels, given the history `m`. -/
def conditionalJoint (m : Fin n → R) (k : ℕ) (z : R × (Fin k → R)) : ℝ :=
  historyWeight P (n+k) z.1 (Fin.append m z.2) / historyMass P m

theorem conditionalJoint_pos (hn : 0 < n) (m : Fin n → R) (k : ℕ) (z : R × (Fin k → R)) :
    0 < conditionalJoint P m k z :=
  div_pos (historyWeight_pos P _ _ _) (historyMass_positive P hn m)

theorem conditionalJoint_hasSum (hn : 0 < n) (m : Fin n → R) (k : ℕ) :
    HasSum (conditionalJoint P m k) 1 := by
  have h := (historyJoint_hasSum P hn m k).div_const (historyMass P m)
  rw [div_self (historyMass_positive P hn m).ne'] at h
  exact h

theorem conditionalJoint_row (m : Fin n → R) (k : ℕ) (r : R) :
    HasSum (fun x => conditionalJoint P m k (r,x)) (posterior P m r) :=
  (historyWeight_marginal P m k r).div_const (historyMass P m)

theorem conditionalJoint_labels (hn : 0 < n) (m : Fin n → R) (k : ℕ) (x : Fin k → R) :
    HasSum (fun r => conditionalJoint P m k (r,x))
      (historyMass P (Fin.append m x) / historyMass P m) :=
  (historyWeight_hasSum P (show 0 < n+k by omega) (Fin.append m x)).div_const (historyMass P m)

end NilpotentActions.RowObservation
end

noncomputable section
namespace NilpotentActions.RowObservation

variable {R E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (P : ℕ → RowObservation R) {n k l : ℕ}

/-- Average a field of the row and future labels, conditional on the prefix `m`. -/
def conditionalMean (m : Fin n → R) (k : ℕ) (f : R × (Fin k → R) → E) : E :=
  ∑' z, conditionalJoint P m k z • f z

def suffixProbability (m : Fin n → R) (x : Fin k → R) : ℝ :=
  historyMass P (Fin.append m x) / historyMass P m

theorem suffixProbability_hasSum (hn : 0 < n) (m : Fin n → R) (k : ℕ) :
    HasSum (fun x : Fin k → R => suffixProbability P m x) 1 := by
  have h := (historyMass_marginal P hn m k).div_const (historyMass P m)
  rw [div_self (historyMass_positive P hn m).ne'] at h
  exact h

theorem conditionalJoint_split (hn : 0 < n) (m : Fin n → R) (x : Fin k → R)
    (r : R) (y : Fin l → R) :
    conditionalJoint P m (k+l) (r,Fin.append x y) =
      suffixProbability P m x * conditionalJoint P (Fin.append m x) l (r,y) := by
  have hW : historyWeight P (n+(k+l)) r (Fin.append m (Fin.append x y)) =
      historyWeight P (n+k+l) r (Fin.append (Fin.append m x) y) := by
    rw [historyWeight_append,historyWeight_append,historyWeight_append P (n+k),
      historyWeight_append P n k]
    simp only [Nat.add_assoc,mul_assoc]
  have h := historyMass_positive P (show 0 < n+k by omega) (Fin.append m x)
  unfold conditionalJoint suffixProbability
  dsimp only
  rw [hW,div_mul_div_comm,mul_comm (historyMass P (Fin.append m x)),mul_div_mul_right _ _ h.ne']

def splitSuffixEquiv (R : Type*) (k l : ℕ) :
    (Fin k → R) × (R × (Fin l → R)) ≃ R × (Fin (k+l) → R) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Fin.appendEquiv k l))))

variable [CompleteSpace E]

theorem conditionalMean_row (m : Fin n → R) (k : ℕ) (f : R → E)
    (hf : Summable (fun z => conditionalJoint P m k z • f z.1)) :
    conditionalMean P m k (fun z => f z.1) = ∑' r, posterior P m r • f r := by
  unfold conditionalMean
  rw [hf.tsum_prod]
  exact tsum_congr fun r => ((conditionalJoint_row P m k r).smul_const (f r)).tsum_eq

theorem conditionalMean_label (hn : 0 < n) (m : Fin n → R) (k : ℕ) (f : (Fin k → R) → E)
    (hf : Summable (fun z => conditionalJoint P m k z • f z.2)) :
    conditionalMean P m k (fun z => f z.2) = ∑' x, suffixProbability P m x • f x := by
  unfold conditionalMean
  rw [← (Equiv.prodComm _ _).tsum_eq]
  refine hf.prod_symm.tsum_prod.trans ?_
  exact tsum_congr fun x => ((conditionalJoint_labels P hn m k x).smul_const (f x)).tsum_eq

/-- First condition on the next `k` labels as well, then average them under
their prefix law. The two normalizing masses at the longer prefix cancel. -/
theorem historyTower (hn : 0 < n) (m : Fin n → R) (k l : ℕ)
    (f : R × (Fin (k+l) → R) → E)
    (hf : Summable (fun z => conditionalJoint P m (k+l) z • f z)) :
    (∑' x : Fin k → R, suffixProbability P m x •
      conditionalMean P (Fin.append m x) l (fun z => f (z.1,Fin.append x z.2))) =
      conditionalMean P m (k+l) f := by
  let e := splitSuffixEquiv R k l
  let F := fun z => conditionalJoint P m (k+l) z • f z
  have h : Summable (F ∘ e) := e.summable_iff.mpr hf
  change _ = ∑' z, F z
  rw [← e.tsum_eq F]
  change _ = ∑' z, (F ∘ e) z
  rw [h.tsum_prod]
  apply tsum_congr
  intro x
  unfold conditionalMean
  rw [← tsum_const_smul'']
  apply tsum_congr
  rintro ⟨r,y⟩
  change _ = conditionalJoint P m (k+l) (r,Fin.append x y) • f (r,Fin.append x y)
  rw [conditionalJoint_split P hn,mul_smul]

end NilpotentActions.RowObservation
end

noncomputable section
namespace NilpotentActions.RowObservation

variable {R E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (P : ℕ → RowObservation R) {n : ℕ}

/-- Jensen's inequality for the squared norm. It is enough to sum the scalar
inequality `2*a*‖f‖ ≤ a² + ‖f‖²` at the norm of the conditional mean. -/
theorem conditionalMean_sq (hn : 0 < n) (m : Fin n → R) (k : ℕ)
    (f : R × (Fin k → R) → E)
    (hf : Summable (fun z => conditionalJoint P m k z * ‖f z‖^2)) :
    Summable (fun z => ‖conditionalJoint P m k z • f z‖) ∧
      ‖conditionalMean P m k f‖^2 ≤ ∑' z, conditionalJoint P m k z * ‖f z‖^2 := by
  let p := conditionalJoint P m k
  let a := ‖conditionalMean P m k f‖
  have ha : 0 ≤ a := norm_nonneg _
  have hp : HasSum p 1 := conditionalJoint_hasSum P hn m k
  have hpos (z) : 0 ≤ p z := (conditionalJoint_pos P hn m k z).le
  have hnorm (z) : ‖p z • f z‖ = p z * ‖f z‖ := by
    rw [norm_smul,Real.norm_of_nonneg (hpos z)]
  have hs : Summable (fun z => ‖p z • f z‖) := by
    refine (hp.summable.add hf).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro z
    change ‖p z • f z‖ ≤ p z + p z * ‖f z‖^2
    rw [hnorm,show p z + p z * ‖f z‖^2 = p z * (1 + ‖f z‖^2) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖f z‖ - 1)]) (hpos z)
  refine ⟨hs,?_⟩
  have hbound : a ≤ ∑' z, ‖p z • f z‖ := norm_tsum_le_tsum_norm hs
  have hpair (z) : (2*a)*‖p z • f z‖ ≤ p z * a^2 + p z * ‖f z‖^2 := by
    rw [hnorm,mul_left_comm,← mul_add]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a - ‖f z‖)]) (hpos z)
  have hsum := (hs.mul_left (2*a)).tsum_le_tsum hpair ((hp.summable.mul_right (a^2)).add hf)
  rw [tsum_mul_left,(hp.summable.mul_right (a^2)).tsum_add hf,tsum_mul_right,hp.tsum_eq,
    one_mul] at hsum
  change a^2 ≤ _
  linarith only [hsum,mul_le_mul_of_nonneg_left hbound (show 0 ≤ 2*a by positivity)]

/-- Conditional means commute with every continuous real-linear map, in
particular with each entry projection on a finite matrix space. -/
theorem conditionalMean_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : Fin n → R) (k : ℕ) (f : R × (Fin k → R) → E) (T : E →L[ℝ] F)
    (hf : Summable (fun z => conditionalJoint P m k z • f z)) :
    T (conditionalMean P m k f) = conditionalMean P m k (fun z => T (f z)) := by
  unfold conditionalMean
  rw [T.map_tsum hf]
  exact tsum_congr fun z => T.map_smul _ _

open scoped Matrix.Norms.Elementwise in
theorem conditionalMean_matrix_apply {I J : Type*} [Fintype I] [Fintype J]
    (m : Fin n → R) (k : ℕ) (f : R × (Fin k → R) → Matrix I J ℂ)
    (hf : Summable (fun z => conditionalJoint P m k z • f z)) (i : I) (j : J) :
    conditionalMean P m k f i j = conditionalMean P m k (fun z => f z i j) := by
  let T : Matrix I J ℂ →L[ℝ] ℂ :=
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_apply_apply i j }
  exact conditionalMean_map P m k f T hf

/-- The unnormalized joint mass, indexed by prefix, row and later labels. -/
def fullHistoryJoint (n k : ℕ) (z : (Fin n → R) × (R × (Fin k → R))) : ℝ :=
  historyWeight P (n+k) z.2.1 (Fin.append z.1 z.2.2)

variable [CompleteSpace E]

theorem conditionalJoint_summable (k : ℕ)
    (f : (Fin n → R) × (R × (Fin k → R)) → E)
    (hf : Summable (fun z => ‖fullHistoryJoint P n k z • f z‖))
    (m : Fin n → R) :
    Summable (fun y => conditionalJoint P m k y • f (m,y)) := by
  have h := (hf.prod_factor m).of_norm
  have hs := h.const_smul (historyMass P m)⁻¹
  simpa only [fullHistoryJoint,conditionalJoint,div_eq_inv_mul,mul_smul] using hs

/-- Testing an integrable field against a bounded function of the prefix gives
the same integral after conditioning. Both sums use the infinite row measure. -/
theorem historyPairing (hn : 0 < n) (k : ℕ)
    (f : (Fin n → R) × (R × (Fin k → R)) → E)
    (hf : Summable (fun z => ‖fullHistoryJoint P n k z • f z‖))
    (g : (Fin n → R) → ℝ) {B : ℝ} (hg : ∀ m, |g m| ≤ B) :
    let F := fun z : (Fin n → R) × (R × (Fin k → R)) => g z.1 • fullHistoryJoint P n k z • f z
    Summable F ∧ HasSum (fun m : Fin n → R =>
      g m • historyMass P m • conditionalMean P m k (fun y => f (m,y))) (∑' z, F z) := by
  intro F
  have hF : Summable F := by
    refine (hf.mul_left B).of_norm_bounded ?_
    intro z
    unfold F
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hg _) (norm_nonneg _)
  refine ⟨hF,hF.hasSum.prod_fiberwise ?_⟩
  intro m
  have hm := (historyMass_positive P hn m).ne'
  have he : (∑' y, F (m,y)) =
      g m • historyMass P m • conditionalMean P m k (fun y => f (m,y)) := by
    unfold conditionalMean
    rw [← tsum_const_smul'',← tsum_const_smul'']
    apply tsum_congr
    intro y
    change g m • historyWeight P (n+k) y.1 (Fin.append m y.2) • f (m,y) =
      g m • historyMass P m • (historyWeight P (n+k) y.1 (Fin.append m y.2) / historyMass P m) •
        f (m,y)
    rw [← mul_smul (historyMass P m),mul_div_cancel₀ _ hm]
  exact he ▸ (hF.prod_factor m).hasSum

end NilpotentActions.RowObservation
end

noncomputable section
namespace NilpotentActions.GradedModel
open RowObservation

private theorem posterior_bounds {V u w z B K R : ℝ} (D : ℝ)
    (hV : 0 ≤ V) (hu : 0 < u) (hw : 0 < w) (hz : 0 < z) (hB : 0 < B) (hK : 1 ≤ K)
    (hmass : Real.exp (-K*2) * V * u ≤ z ∧ z ≤ B * V * u)
    (hlog : -K*(R+1) ≤ Real.log (w/u) ∧ Real.log (w/u) ≤ 1 + (-(1/2:ℝ))*R) :
    V*(w/z) ≤ Real.exp 1 / Real.exp (-K*2) * Real.exp (-(1/2:ℝ)*R) ∧
    (R ≤ D → Real.exp (-K*(D+1)) / B ≤ V*(w/z)) := by
  rw [← mul_div_assoc]
  constructor
  · have h := (Real.log_le_iff_le_exp (div_pos hw hu)).mp hlog.2
    rw [Real.exp_add,div_le_iff₀ hu] at h
    apply (div_le_iff₀ hz).mpr
    calc
      _ ≤ V*(Real.exp 1 * Real.exp (-(1/2:ℝ)*R) * u) := mul_le_mul_of_nonneg_left h hV
      _ = Real.exp 1 / Real.exp (-K*2) * Real.exp (-(1/2:ℝ)*R) *
          (Real.exp (-K*2) * V * u) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass.1 (by positivity)
  · intro hD
    have hl : -K*(D+1) ≤ Real.log (w/u) :=
      (mul_le_mul_of_nonpos_left (add_le_add hD le_rfl)
        (neg_nonpos.mpr (zero_le_one.trans hK))).trans hlog.1
    have h := (le_div_iff₀ hu).mp ((Real.le_log_iff_exp_le (div_pos hw hu)).mp hl)
    apply (le_div_iff₀ hz).mpr
    calc
      _ ≤ Real.exp (-K*(D+1)) / B * (B * V * u) :=
        mul_le_mul_of_nonneg_left hmass.2 (by positivity)
      _ = V * (Real.exp (-K*(D+1)) * u) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h hV

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- The posterior with respect to counting measure divided by the row volume
decays exponentially. Its lower bound on a fixed ball depends on that ball's
radius, while the minimum scale ratio and the upper bound depend only on the model. -/
theorem posteriorLocal :
    ∃ L₀ B : ℝ, 2 ≤ L₀ ∧ 0 < B ∧ ∀ D : ℝ, ∃ a : ℝ, 0 < a ∧
    ∀ (side : ProductTileSide) (c : ℕ → ℤ) {t : ℕ → ℝ} (ht : ∀ j, 1 ≤ t j) {L : ℝ},
      L₀ ≤ L → ∀ k, ObservationAncestors c t L k →
      ∀ (m : Fin (k+1) → M.IncidenceRow) (r : M.IncidenceRow),
      let P := M.observationSequence side c ht
      let R := M.observationDistance side (c k) r (m (Fin.last k)) / t k
      (t k)^M.rowDimension * posterior P m r ≤ B * Real.exp (-(1/2:ℝ)*R) ∧
        (R ≤ D → a ≤ (t k)^M.rowDimension * posterior P m r) := by
  obtain ⟨L₀,K,C,hL₀,hK,hC,h⟩ := M.historyMass_compare
  refine ⟨L₀,Real.exp 1 / Real.exp (-K*2),hL₀,by positivity,fun D =>
    ⟨Real.exp (-K*(D+1)) / C,by positivity,?_⟩⟩
  intro side c t ht L hL k hpath m r P R
  obtain ⟨hmass,hlog⟩ := h side c ht hL k hpath m
  exact posterior_bounds D (pow_nonneg (zero_le_one.trans (ht k)) _)
    (historyWeight_pos P _ (m (Fin.last k)) m) (historyWeight_pos P _ r m)
    (historyMass_pos P m) hC hK hmass (hlog r)

end NilpotentActions.GradedModel

namespace NilpotentActions

/-- The left endpoint of the level-`j` column containing the integer `z`. -/
def observationColumn (L K : ℕ) (z : ℤ) (j : ℕ) : ℤ :=
  z / (scale L K j:ℤ) * (scale L K j:ℤ)

theorem observationColumn_mem {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (z : ℤ) (j : ℕ) :
    z ∈ tileInterval (scale L K j) (z / (scale L K j:ℤ)) :=
  (mem_tileInterval_iff (pow_pos (by omega : 0 < L) _) z _).mpr rfl

/-- The fixed nested columns satisfy the hypotheses of both estimates. -/
theorem observationColumnPath {L K k : ℕ} (hL : 2 ≤ L) (hk : k ≤ K) (z : ℤ) :
    (∀ j, 1 ≤ (scale L K j:ℝ)) ∧
      ObservationAncestors (observationColumn L K z) (fun j => (scale L K j:ℝ)) L k := by
  have hs (j) : 0 < scale L K j := pow_pos (by omega : 0 < L) _
  refine ⟨fun j => by exact_mod_cast (show 1 ≤ scale L K j from hs j),?_,?_⟩
  · intro j hj
    have hc : observationColumn L K z k ∈ tileInterval (scale L K k) (z / (scale L K k:ℤ)) := by
      apply (tileInterval_offset _ _ _).mp
      rw [observationColumn,sub_self,Finset.mem_Ico]
      exact ⟨le_rfl,by exact_mod_cast hs k⟩
    have h := productTileColumns_nested hj (observationColumn_mem hL K z k)
      (observationColumn_mem hL K z j) hc
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp ((tileInterval_offset _ _ _).mpr h)
    rw [← Int.cast_sub]
    have hb : |observationColumn L K z k - observationColumn L K z j| ≤ (scale L K j:ℤ) :=
      (abs_of_nonneg h₁).trans_le h₂.le
    exact_mod_cast hb
  · intro j hj
    have hL₀ : (L:ℝ) ≠ 0 := by positivity
    unfold scale
    push_cast
    rw [show K+1-j = k-j+(K+1-k) by omega,pow_add,inv_pow,← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hL₀),one_mul]

end NilpotentActions
end
