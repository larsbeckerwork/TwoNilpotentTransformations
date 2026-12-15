module

public import Nilpotent.Incidence.OriginAverages
public import Nilpotent.Incidence.SampledKernels

/-!
# Tensor approximation
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

section Range
variable {ι X D : Type*} [Fintype ι] [Fintype X] [Fintype D] {Q N : ℕ}
  (c : X → D) (p : X → ι → ℤ)

def incidenceRange (Q N : ℕ) (c : X → D) (p : X → ι → ℤ) :=
  (incidenceSynthesis Q N c p).toLinearMap.range

omit [Fintype X] in
theorem order_label_exists {q : ℕ} [NeZero q] (hq : q ≤ Q) (a : ι → ZMod q) :
    ∃ b : RetainedLabel ι Q, ∀ x, retainedCharacter p b x =
      finiteCoordinateCharacter a (cellResidue p q x) := by
  have hd := coordinate_addOrderOf_dvd a
  have hp := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
  have ht := (Nat.le_of_dvd (NeZero.pos q) hd).trans hq
  let n : Fin Q := ⟨addOrderOf a-1,by omega⟩
  have hn : addOrderOf a = n.val+1 := by dsimp [n]; omega
  have hd' : n.val+1 ∣ q := hn ▸ hd
  obtain ⟨b,hb,he⟩ := order_eq_liftFrequency hd' a hn
  refine ⟨⟨n,b,hb⟩,fun x => ?_⟩
  rw [← he]
  exact (cellCharacter_reduce p hd' b x).symm

theorem masked_mode_mem_range [DecidableEq D] (hN : 0 < N) {q : ℕ} [NeZero q]
    (hq : q ≤ Q) (d : D) (a : ι → ZMod q) :
    (WithLp.toLp 2 fun x => if c x = d then finiteCoordinateCharacter a (cellResidue p q x)
        else 0 : EuclideanSpace ℂ X) ∈ incidenceRange Q N c p := by
  obtain ⟨b,hb⟩ := order_label_exists p hq a
  refine ⟨(Real.sqrt N : ℂ) • EuclideanSpace.single (d,b) 1,?_⟩
  ext x
  have hn : (Real.sqrt N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  rw [map_smul,PiLp.smul_apply,smul_eq_mul]
  change (Real.sqrt N : ℂ) *
    (cellSynthesis N c (retainedCharacter p) (EuclideanSpace.single (d,b) 1) x) = _
  rw [cellSynthesis_apply]
  by_cases h : c x = d <;> simp [h,hb,mul_inv_cancel_left₀ hn]

theorem cell_periodic_mem_range [DecidableEq D] (hN : 0 < N)
    {q : ℕ} [NeZero q] (hq : q ≤ Q)
    (v : EuclideanSpace ℂ X)
    (hv : ∀ x y, c x = c y → cellResidue p q x = cellResidue p q y → v x = v y) :
    v ∈ incidenceRange Q N c p := by
  let f (d : D) (z : ι → ZMod q) :=
    if h : ∃ x, c x = d ∧ cellResidue p q x = z then v h.choose else (0:ℂ)
  have he (x : X) : f (c x) (cellResidue p q x) = v x := by
    let h : ∃ y, c y = c x ∧ cellResidue p q y = cellResidue p q x := ⟨x,rfl,rfl⟩
    dsimp only [f]
    rw [dif_pos h]
    exact hv _ _ h.choose_spec.1 h.choose_spec.2
  let u (d : D) : EuclideanSpace ℂ (ι → ZMod q) := WithLp.toLp 2 (f d)
  let mask (d : D) (a : ι → ZMod q) : EuclideanSpace ℂ X :=
    WithLp.toLp 2 fun x => if c x = d then finiteCoordinateCharacter a (cellResidue p q x) else 0
  have hx : v = ∑ d, ∑ a, coordinateOrderCoeff a (u d) • mask d a := by
    ext x
    rw [WithLp.ofLp_sum,Finset.sum_apply,sum_eq_single (c x)]
    · have h := congrArg (fun w : EuclideanSpace ℂ (ι → ZMod q) => w (cellResidue p q x))
        (coordinateFourier_sum (u (c x)))
      change (∑ a, coordinateOrderCoeff a (u (c x)) • coordinateModeVector a)
        (cellResidue p q x) = f (c x) (cellResidue p q x) at h
      rw [he] at h
      simpa [WithLp.ofLp_sum,Finset.sum_apply,mask,coordinateModeVector] using h.symm
    · intro d _ hd
      simp [WithLp.ofLp_sum,Finset.sum_apply,mask,Ne.symm hd]
    · simp
  rw [hx]
  exact Submodule.sum_mem _ fun d _ => Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (masked_mode_mem_range c p hN hq d a)

end Range

section Projection

open scoped InnerProductSpace

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem windowKernel_output (K : X → Y → ℂ)
    (P : Submodule ℂ (EuclideanSpace ℂ X))
    (h : ∀ y, (WithLp.toLp 2 fun x => K x y : EuclideanSpace ℂ X) ∈ P)
    (v : EuclideanSpace ℂ Y) : windowKernel K v ∈ P := by
  have he : windowKernel K v =
      ∑ y, v y • (WithLp.toLp 2 fun x => K x y : EuclideanSpace ℂ X) := by
    ext x
    simp only [windowKernel_apply,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,
      mul_comm]
  rw [he]
  exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (h y)

theorem remove_output_projection (P : Submodule ℂ (EuclideanSpace ℂ X))
    (T A : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X) (h : ∀ v, A v ∈ P) :
    ‖(1 - P.starProjection) ∘L T‖ ≤ ‖T-A‖ := by
  have he : (1 - P.starProjection) ∘L T = Pᗮ.starProjection ∘L (T-A) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [P.starProjection_orthogonal]
    simp only [ContinuousLinearMap.comp_apply,sub_apply,
      one_apply_eq_self,ContinuousLinearMap.id_apply,map_sub,
      Submodule.starProjection_eq_self_iff.mpr (h v)]
    abel
  rw [he]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  exact (Pᗮ.norm_starProjection_apply_le _).trans ((T-A).le_opNorm _)

theorem remove_input_projection (P : Submodule ℂ (EuclideanSpace ℂ X))
    (T A : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ Y) (h : ∀ v, A.adjoint v ∈ P) :
    ‖T ∘L (1 - P.starProjection)‖ ≤ ‖T-A‖ := by
  have hp : P.starProjection.adjoint = P.starProjection := isSelfAdjoint_starProjection _
  rw [← ContinuousLinearMap.adjoint.norm_map (T ∘L _),
    ← ContinuousLinearMap.adjoint.norm_map (T-A),ContinuousLinearMap.adjoint_comp,
    map_sub,map_sub,hp,ContinuousLinearMap.adjoint_one]
  exact remove_output_projection _ _ _ h

end Projection

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace ContDiff
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {W V : Finset M.IncidenceRow} {J Q t N : ℕ}
local instance periodicIndexFintype : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

variable [M.AxisLaws]

theorem integralRowChart_cast (first : Bool) (q : ℕ) (x : ℤ) (r : W) :
    M.reduceIntegerPoint q (M.integralRowChart first (x,r.val)) =
      M.finiteRowChart first q ((x:ZMod q),cellResidue (M.localRow W) q r) := by
  let φ := Int.castRingHom (ZMod q)
  have h : M.residueRowSplit q (cellResidue (M.localRow W) q r) =
      ((r.val.1 : ZMod q),M.verticalCoefficientHom φ r.val.2) := by
    have he := M.residueRowSplit_cast q (M.latticeRowSplit.symm r.val)
    rw [Equiv.apply_symm_apply] at he
    exact he
  cases first
  · change M.coefficientHom φ (M.xAxis x * M.yAxis r.val.1 * r.val.2.val) =
      M.rowXY (((x:ZMod q),(M.residueRowSplit q (cellResidue (M.localRow W) q r)).1),
        (M.residueRowSplit q (cellResidue (M.localRow W) q r)).2)
    rw [h,map_mul,map_mul,M.coefficientHom_xAxis,M.coefficientHom_yAxis]
    rfl
  · change M.coefficientHom φ (M.yAxis x * M.xAxis r.val.1 * r.val.2.val) =
      M.rowYX (((M.residueRowSplit q (cellResidue (M.localRow W) q r)).1,(x:ZMod q)),
        (M.residueRowSplit q (cellResidue (M.localRow W) q r)).2)
    rw [h,map_mul,map_mul,M.coefficientHom_xAxis,M.coefficientHom_yAxis]
    rfl

theorem latticeOrder_periodic (q : ℕ) (x y' : ℤ) (r r' : W) (s s' : V)
    (hr : cellResidue (M.localRow W) q r = cellResidue (M.localRow W) q r')
    (hs : cellResidue (M.localRow V) q s = cellResidue (M.localRow V) q s') :
    M.latticeHorizontalOrder q (M.windowDifference x y' r.val s.val).coord =
      M.latticeHorizontalOrder q (M.windowDifference x y' r'.val s'.val).coord := by
  have h : M.reduceIntegerPoint q (M.windowDifference x y' r.val s.val) =
      M.reduceIntegerPoint q (M.windowDifference x y' r'.val s'.val) := by
    simp only [windowDifference,map_mul,map_inv,M.integralRowChart_cast,hr,hs]
  unfold latticeHorizontalOrder
  split
  · rename_i hq
    let : NeZero q := ⟨hq.ne'⟩
    exact congrArg (M.horizontalOrderDensity q) h
  · rfl

def periodicProfile (ψ : ℝ → ℝ) (B : ℝ) (ρ : (M.Index → ℝ) → ℝ) (Q t q : ℕ)
    (a : W → M.WindowRealRow) (b : V → M.WindowRealRow) (s : V) (r : W) : ℂ :=
  (t:ℂ)⁻¹ * ∑ x : windowSlots t, ∑ y' : windowSlots t,
    windowScalar ψ B t * ((((t : ℂ)^M.homogeneousDimension)⁻¹ *
      (M.horizontalSmoothProfile ψ ρ Q
        (M.windowArgument (((x.val : ℝ)/t,(y'.val : ℝ)/t),a r,b s)) : ℂ)) *
      M.latticeHorizontalOrder q (M.windowDifference x.val y'.val r.val s.val).coord)

omit [M.AxisLaws] in
theorem periodicProfile_entry (ψ : ℝ → ℝ) (B : ℝ) (ρ : (M.Index → ℝ) → ℝ) (Q t : ℕ)
    (a : W → M.WindowRealRow) (b : V → M.WindowRealRow) (s : V) (r : W) :
    M.windowProfileEntry ψ B ρ Q t a b s r =
      ∑ q ∈ Icc 1 Q, M.periodicProfile ψ B ρ Q t q a b s r := by
  simp only [windowProfileEntry,windowProfileTerm,periodicProfile,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm

theorem periodicProfile_congr (ψ : ℝ → ℝ) (B : ℝ) (ρ : (M.Index → ℝ) → ℝ)
    (Q t q : ℕ) (a : W → M.WindowRealRow) (b : V → M.WindowRealRow)
    (r r' : W) (s s' : V) (ha : a r = a r') (hb : b s = b s')
    (hr : cellResidue (M.localRow W) q r = cellResidue (M.localRow W) q r')
    (hs : cellResidue (M.localRow V) q s = cellResidue (M.localRow V) q s') :
    M.periodicProfile ψ B ρ Q t q a b s r = M.periodicProfile ψ B ρ Q t q a b s' r' := by
  unfold periodicProfile
  simp only [ha,hb,M.latticeOrder_periodic q _ _ _ _ _ _ hr hs]

def localRange (Q N : ℕ) (c : W → M.CellIndex J) : Submodule ℂ (EuclideanSpace ℂ W) :=
  (M.localSynthesis Q N c).toLinearMap.range

def euclideanProjection {X : Type*} [Fintype X] (P : Submodule ℂ (EuclideanSpace ℂ X)) :=
  P.starProjection

def localProjection (Q N : ℕ) (c : W → M.CellIndex J) :=
  euclideanProjection (M.localRange Q N c)

theorem frozenProfile_range (ψ : ℝ → ℝ) (B : ℝ) (ρ : (M.Index → ℝ) → ℝ)
    (Q t : ℕ) (hN : 0 < N)
    (cX : W → M.CellIndex J) (cY : V → M.CellIndex J)
    (a b : M.CellIndex J → M.WindowRealRow) :
    let A := M.frozenProfile ψ B ρ Q t (a ∘ cX) (b ∘ cY)
    (∀ f, A f ∈ M.localRange Q N cY) ∧
    (∀ g, A.adjoint g ∈ M.localRange Q N cX) := by
  intro A
  let F := M.periodicProfile (W := W) (V := V) ψ B ρ Q t
  let K (q : ℕ) := F q (a ∘ cX) (b ∘ cY)
  have he : A = ∑ q ∈ Icc 1 Q, windowKernel (K q) := by
    apply ContinuousLinearMap.ext
    intro f
    ext s
    simp only [A,frozenProfile,windowKernel_apply,M.periodicProfile_entry,K,F,sum_mul,
      ContinuousLinearMap.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
    exact sum_comm
  rw [he]
  constructor
  · intro f
    rw [ContinuousLinearMap.sum_apply]
    apply Submodule.sum_mem
    intro q hq
    obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp hq
    let : NeZero q := ⟨Nat.ne_of_gt hq₁⟩
    apply windowKernel_output
    intro r
    apply cell_periodic_mem_range cY (M.localRow V) hN hq₂
    intro s s' hc hs
    exact M.periodicProfile_congr ψ B ρ Q t q (a ∘ cX) (b ∘ cY) r r s s' rfl (congrArg b hc) rfl hs
  · intro g
    rw [map_sum,ContinuousLinearMap.sum_apply]
    apply Submodule.sum_mem
    intro q hq
    obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp hq
    let : NeZero q := ⟨Nat.ne_of_gt hq₁⟩
    rw [windowKernel_adjoint]
    apply windowKernel_output
    intro s
    apply cell_periodic_mem_range cX (M.localRow W) hN hq₂
    intro r r' hc hr
    exact congrArg star (M.periodicProfile_congr ψ B ρ Q t q (a ∘ cX) (b ∘ cY)
      r r' s s (congrArg a hc) rfl hr rfl)

end GradedModel

end NilpotentActions
end

noncomputable section
open MeasureTheory Finset
open scoped Classical InnerProductSpace ContDiff NNReal
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]
  {W V : Finset M.IncidenceRow} {J Q t N : ℕ}
local instance projectionIndexFintype : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

theorem unweighted_projection_of_error (ψ : ℝ → ℝ) (B : ℝ)
    (ρ : (M.Index → ℝ) → ℝ) (Q t : ℕ) (hN : 0 < N)
    (cX : W → M.CellIndex J) (cY : V → M.CellIndex J)
    (a b : M.CellIndex J → M.WindowRealRow) {E : ℝ}
    (hE : ‖(M.windowIncidence t W V).adjoint -
      M.frozenProfile ψ B ρ Q t (a ∘ cX) (b ∘ cY)‖ ≤ E) :
    ‖(1 - M.localProjection Q N cX) ∘L M.windowIncidence t W V‖ +
      ‖M.windowIncidence t W V ∘L (1 - M.localProjection Q N cY)‖ ≤ 2 * E := by
  let T := M.windowIncidence t W V
  let A := M.frozenProfile ψ B ρ Q t (a ∘ cX) (b ∘ cY)
  obtain ⟨hY,hX⟩ := M.frozenProfile_range ψ B ρ Q t hN cX cY a b
  have h : ‖T - A.adjoint‖ ≤ E := by
    rw [← ContinuousLinearMap.adjoint.norm_map (T - A.adjoint),map_sub,
      ContinuousLinearMap.adjoint_adjoint]
    exact hE
  have h₁ := remove_output_projection (M.localRange Q N cX) T A.adjoint hX
  have h₂ := remove_input_projection (M.localRange Q N cY) T A.adjoint (by
    rw [ContinuousLinearMap.adjoint_adjoint]
    exact hY)
  rw [two_mul]
  exact add_le_add (h₁.trans h) (h₂.trans h)

/-- Both complementary projections cost at most twice the compressed
profile error. The representatives depend only on the real cell. -/
theorem unweighted_projection
    (ψ : ℝ → ℝ) (hψd : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ ψ x)
    (h1 : ∀ x, |x| ≤ 1 → ψ x = 1)
    {B : ℝ} (hB : 1 ≤ B) (hψS : ∀ x, B < |x| → ψ x = 0)
    (ρ : (M.Index → ℝ) → ℝ) (H Nρ : ℝ≥0) (hρd : ContDiff ℝ 1 ρ)
    (hρL : LipschitzWith H ρ) (hρ : ∀ x, 0 ≤ ρ x) (hρN : ∀ x, ‖ρ x‖ ≤ Nρ)
    (hρM : (∫ x, ρ x) = 1) {F : ℝ} (hF : 1 ≤ F) (hρS : ∀ x, F < ‖x‖ → ρ x = 0)
    {U R D : ℝ} (hU : 0 ≤ U) (hR : 1 ≤ R) (hD : 0 ≤ D) :
    ∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∃ E ≥ (0 : ℝ),
      ∀ {Q t J N : ℕ}, 2 ≤ Q → 0 < t → C*(Q : ℝ)^C ≤ t → 0 < J → 0 < N →
      ∀ {σ : M.Point ℝ} {W V : Finset M.IncidenceRow}
        {cX : W → M.CellIndex J} {cY : V → M.CellIndex J}
        {a b : M.CellIndex J → M.WindowRealRow},
        InWindow t W → InWindow t V →
        (W.card : ℝ) ≤ U*(t : ℝ)^(M.homogeneousDimension-1) →
        (V.card : ℝ) ≤ U*(t : ℝ)^(M.homogeneousDimension-1) →
        M.WindowApprox t σ R D J W (a ∘ cX) → M.WindowApprox t σ R D J V (b ∘ cY) →
        ‖(1 - M.localProjection Q N cX) ∘L M.windowIncidence t W V‖ +
          ‖M.windowIncidence t W V ∘L (1 - M.localProjection Q N cY)‖ ≤
          E*((Q : ℝ)^(-c) + (Q : ℝ)^M.windowProfileExponent/J) := by
  obtain ⟨c,hc,C,hC,E,hE,he⟩ := M.compressed_profile_error ψ hψd hψ h1 hB hψS
    ρ H Nρ hρd hρL hρ hρN hρM hF hρS hU hR hD
  refine ⟨c,hc,C,hC,2*E,by positivity,?_⟩
  intro Q t J N hQ ht hqt hJ hN σ W V cX cY a b hW hV hw hv ha hb
  rw [mul_assoc]
  exact M.unweighted_projection_of_error ψ B ρ Q t hN cX cY a b
    (he hQ ht hqt hJ hW hV hw hv ha hb)

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

section Operators
variable {X Y D ι : Type*} [Fintype X] [Fintype Y] [Fintype D] [Fintype ι]

def rowMultiplier (a : X → ℝ) : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X :=
  LinearMap.toContinuousLinearMap {
    toFun v := WithLp.toLp 2 fun i => (a i:ℂ) * v i
    map_add' v w := by ext i; simp [mul_add]
    map_smul' c v := by ext i; simp [mul_left_comm c]
  }

theorem rowMultiplier_apply (a : X → ℝ) (v : EuclideanSpace ℂ X) (i : X) :
    rowMultiplier a v i = (a i:ℂ)*v i := rfl

theorem rowMultiplier_norm {a : X → ℝ} {K : ℝ} (hK : 0 ≤ K) (ha : ∀ i, ‖a i‖ ≤ K) :
    ‖rowMultiplier a‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  exact vertexMul_bound (fun x => (a x:ℂ)) hK (fun i => by simpa using ha i)

theorem rowMultiplier_sub {a b : X → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i, ‖a i-b i‖ ≤ K) : ‖rowMultiplier a-rowMultiplier b‖ ≤ K := by
  have he : rowMultiplier a - rowMultiplier b = rowMultiplier (fun i => a i-b i) := by
    apply ContinuousLinearMap.ext
    intro v
    ext i
    simp [rowMultiplier_apply,sub_mul]
  rw [he]
  exact rowMultiplier_norm hK h

theorem rowMultiplier_adjoint (a : X → ℝ) :
    (rowMultiplier a).adjoint = rowMultiplier a := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply,RCLike.inner_apply',rowMultiplier_apply,map_mul,
    Complex.conj_ofReal]
  exact sum_congr rfl fun i _ => by ring

theorem rowMultiplier_cell (Q N : ℕ) (c : X → D) (p : X → ι → ℤ) (a : D → ℝ)
    {f : EuclideanSpace ℂ X} (hf : f ∈ incidenceRange Q N c p) :
    rowMultiplier (a ∘ c) f ∈ incidenceRange Q N c p := by
  obtain ⟨v,rfl⟩ := hf
  refine ⟨WithLp.toLp 2 fun z => (a z.1:ℂ)*v z,?_⟩
  ext i
  change incidenceSynthesis Q N c p (WithLp.toLp 2 fun z => (a z.1:ℂ)*v z) i =
    (a (c i):ℂ) * incidenceSynthesis Q N c p v i
  rw [incidenceSynthesis,cellSynthesis_apply,cellSynthesis_apply]
  simp only [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem projection_remove_norm (P : Submodule ℂ (EuclideanSpace ℂ X)) :
    ‖P.starProjection‖ ≤ 1 ∧ ‖1 - P.starProjection‖ ≤ 1 := by
  have hb (S : Submodule ℂ (EuclideanSpace ℂ X)) : ‖S.starProjection‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    exact fun x => by rw [one_mul]; exact S.norm_starProjection_apply_le x
  refine ⟨hb P,?_⟩
  have h := hb Pᗮ
  rw [P.starProjection_orthogonal] at h
  exact h

theorem projection_error_bound (PX : Submodule ℂ (EuclideanSpace ℂ X))
    (PY : Submodule ℂ (EuclideanSpace ℂ Y))
    (T : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X) :
    ‖T - PX.starProjection ∘L T ∘L PY.starProjection‖ ≤
      ‖(1-PX.starProjection) ∘L T‖ + ‖T ∘L (1-PY.starProjection)‖ := by
  have he : T - PX.starProjection ∘L T ∘L PY.starProjection =
      (1-PX.starProjection) ∘L T + PX.starProjection ∘L (T ∘L (1-PY.starProjection)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (le_refl _) ?_)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (projection_remove_norm PX).1)

theorem sandwich_norm {A : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X}
    {T : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X}
    {B : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ Y}
    {a t b : ℝ} (ha : ‖A‖ ≤ a) (ht : ‖T‖ ≤ t) (hb : ‖B‖ ≤ b) :
    ‖A ∘L T ∘L B‖ ≤ a * (t * b) := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul ha ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul ht hb (norm_nonneg _) ((norm_nonneg _).trans ht))) (norm_nonneg _)
    ((norm_nonneg _).trans ha)

theorem sandwich_sub_bound {A A' : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X}
    {T T' : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X}
    {B B' : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ Y}
    {a b α β ε : ℝ} (ha : ‖A'‖ ≤ a) (ht : ‖T‖ ≤ 1) (ht' : ‖T'‖ ≤ 1) (hb : ‖B‖ ≤ b)
    (hA : ‖A-A'‖ ≤ α) (hB : ‖B-B'‖ ≤ β) (hT : ‖T-T'‖ ≤ ε) :
    ‖A ∘L T ∘L B - A' ∘L T' ∘L B'‖ ≤ α*b + a*ε*b + a*β := by
  have he : A ∘L T ∘L B - A' ∘L T' ∘L B' =
      (A-A') ∘L T ∘L B + A' ∘L (T-T') ∘L B + A' ∘L T' ∘L (B-B') := by
    apply ContinuousLinearMap.ext
    intro v
    simp
  rw [he]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add (sandwich_norm hA ht hb)
    (sandwich_norm ha hT hb))) (sandwich_norm ha ht' hB)).trans_eq ?_
  ring

theorem weighted_sandwich_projection
    {T : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X} (ht : ‖T‖ ≤ 1)
    (PX : Submodule ℂ (EuclideanSpace ℂ X)) (PY : Submodule ℂ (EuclideanSpace ℂ Y))
    {f f' : X → ℝ} {g g' : Y → ℝ} {a b α β ε : ℝ}
    (ha : ‖rowMultiplier f'‖ ≤ a) (hb : ‖rowMultiplier g‖ ≤ b)
    (hA : ‖rowMultiplier f-rowMultiplier f'‖ ≤ α)
    (hB : ‖rowMultiplier g-rowMultiplier g'‖ ≤ β)
    (hx : ∀ v ∈ PX, rowMultiplier f' v ∈ PX)
    (hy : ∀ v ∈ PY, rowMultiplier g' v ∈ PY)
    (hT : ‖(1-PX.starProjection) ∘L T‖ + ‖T ∘L (1-PY.starProjection)‖ ≤ ε) :
    let S := rowMultiplier f ∘L T ∘L rowMultiplier g
    ‖S - PX.starProjection ∘L S ∘L PY.starProjection‖ ≤ 2*(α*b + a*ε*b + a*β) := by
  intro S
  let T' := PX.starProjection ∘L T ∘L PY.starProjection
  let S' := rowMultiplier f' ∘L T' ∘L rowMultiplier g'
  have ht' : ‖T'‖ ≤ 1 := by
    simpa using sandwich_norm (projection_remove_norm PX).1 ht (projection_remove_norm PY).1
  have hs : ‖S-S'‖ ≤ α*b + a*ε*b + a*β :=
    sandwich_sub_bound ha ht ht' hb hA hB ((projection_error_bound PX PY T).trans hT)
  have h₁ (v) : S' v ∈ PX := hx _ (PX.starProjection_apply_mem _)
  have h₂ (v) : S'.adjoint v ∈ PY := by
    have hm : PY.starProjection.adjoint = PY.starProjection := isSelfAdjoint_starProjection _
    simp only [S',T',ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,
      rowMultiplier_adjoint,hm]
    exact hy _ (PY.starProjection_apply_mem _)
  rw [two_mul]
  exact (projection_error_bound PX PY S).trans
    (add_le_add ((remove_output_projection PX S S' h₁).trans hs)
      ((remove_input_projection PY S S' h₂).trans hs))

end Operators

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

theorem windowGraph_axis {U : Type*} (V : Finset (ℤ × U)) (b : ℤ → U)
    {t : ℕ} (ht : 0 < t) (hV : InWindow t V) :
    ∑ s : V, ‖(if b s.val.1 = s.val.2 then (t:ℂ)⁻¹ else 0 : ℂ)‖ ≤ 1 := by
  let S := univ.filter fun s : V => b s.val.1 = s.val.2
  have hs : S.card ≤ t := by
    have h : S.card ≤ (windowSlots t).card := by
      apply card_le_card_of_injOn (fun s : V => s.val.1) (fun s _ => hV _ s.property)
      intro r hr s hs he
      apply Subtype.ext
      refine Prod.ext he ?_
      exact (mem_filter.mp hr).2.symm.trans ((congrArg b he).trans (mem_filter.mp hs).2)
    simpa only [windowSlots_card] using h
  simp only [apply_ite norm,norm_inv,Complex.norm_natCast,norm_zero,← sum_filter,sum_const,nsmul_eq_mul]
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  exact_mod_cast hs

theorem windowGraph_norm {U : Type*} {W V : Finset (ℤ × U)}
    (κ : ℤ × ℤ → Equiv.Perm U) {t : ℕ} (ht : 0 < t) (hW : InWindow t W) (hV : InWindow t V) :
    ‖windowGraph t W V κ‖ ≤ 1 := by
  let A : Matrix W V ℂ := fun r s =>
    if κ (r.val.1,s.val.1) r.val.2 = s.val.2 then (t:ℂ)⁻¹ else 0
  have he : windowGraph t W V κ = A.toEuclideanLin.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    ext i
    rfl
  rw [he]
  apply schur_unit_norm
  · intro r
    exact windowGraph_axis V (fun y => κ (r.val.1,y) r.val.2) ht hV
  · intro s
    refine le_trans ?_ (windowGraph_axis W (fun x => (κ (x,s.val.1)).symm s.val.2) ht hW)
    apply sum_le_sum
    intro r _
    by_cases h : κ (r.val.1,s.val.1) r.val.2 = s.val.2
    · have h' : (κ (r.val.1,s.val.1)).symm s.val.2 = r.val.2 :=
        by rw [← h,Equiv.symm_apply_apply]
      simp [A,h,h']
    · simp [A,h,Equiv.symm_apply_eq,Ne.symm h]

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) {B J : ℕ}
local instance cellCornerIndex : Fintype M.Index := M.finiteIndex

def rowCorner (B : ℕ) (i : M.CellIndex J) : M.RealIncidenceRow :=
  (horizontalKnot J i.1,fun k => 2*B*horizontalKnot J (i.2 k)-B)

theorem rowCorner_dist {i : M.CellIndex J} {r : M.RealIncidenceRow}
    (hr : r ∈ M.incidenceCell B J i) :
    dist r (M.rowCorner B i) ≤ (1+2*B)/J := by
  have hJ : 0 < J := Nat.zero_lt_of_lt i.1.isLt
  have h₁ : (J:ℝ)⁻¹ ≤ (1+2*B)/J := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  rw [dist_eq_norm,Prod.norm_def]
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_)
  · change ‖r.1-horizontalKnot J i.1‖ ≤ _
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hr.1.1)]
    exact ((sub_le_sub_right hr.1.2.le _).trans_eq (signCell_length J i.1)).trans h₁
  · obtain ⟨h₀,h⟩ := hr.2 k (Set.mem_univ _)
    change ‖r.2 k-(2*B*horizontalKnot J (i.2 k)-B)‖ ≤ _
    rw [Real.norm_of_nonneg (sub_nonneg.mpr h₀)]
    refine (sub_le_sub_right h.le _).trans ?_
    rw [sub_sub_sub_cancel_right,← mul_sub,signCell_length,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem rowCorner_estimate {f : M.RealIncidenceRow → ℝ}
    {L : NNReal} (hL : ∀ k, LipschitzOnWith L f (Prod.fst ⁻¹' signCell (2^d) k))
    (hJ : 0 < J) (hd : 2^d ∣ J) {i : M.CellIndex J} {r : M.RealIncidenceRow}
    (hr : r ∈ M.incidenceCell B J i) :
    ‖f r - f (M.rowCorner B i)‖ ≤ (L:ℝ)*((1+2*B)/J) := by
  obtain ⟨j,_,hs⟩ := signCell_nested (by positivity) hJ hd i.1.isLt
  have hu : (M.rowCorner B i).1 ∈ signCell J i.1 :=
    ⟨le_rfl,horizontalKnot_lt hJ _⟩
  have he := (hL j).dist_le_mul r (hs hr.1) _ (hs hu)
  rw [dist_eq_norm] at he
  exact he.trans (mul_le_mul_of_nonneg_left (M.rowCorner_dist hr) L.property)

variable [M.ProductLaws]

def sampleRow (t : ℕ) (w : M.CutoffVertical) (r : M.IncidenceRow) :=
  M.incidenceLeft (M.edgePoint t w (M.packEdge r 0))

theorem sampleWeight_eq (t : ℕ) (w : M.CutoffVertical) (r s : M.IncidenceRow) :
    M.sampleWeight t w (M.packEdge r s.1) =
      M.incidenceCutoff (M.sampleRow t w r).1 (M.sampleRow t w s).1 (M.sampleRow t w r).2 := by
  have hx (r : M.IncidenceRow) : M.latticeRowSplit.symm r none = r.1 := rfl
  simp only [sampleWeight,incidenceWeight,sampleRow,incidenceLeft,edgePoint,shiftedEdge,
    edgeTranslate,edgeAsPi_symm_apply,edgeNormalize,packEdge,hx,edgeWeight]

theorem weightedWindow_expansion (t : ℕ) (w : M.CutoffVertical)
    (W V : Finset M.IncidenceRow)
    {I : Type*} [Fintype I] (a b : I → M.RealIncidenceRow → ℝ)
    (h : ∀ x y u v, M.incidenceCutoff x y u = ∑ i, a i (x,u) * b i (y,v)) :
    M.weightedWindow t w W V =
      ∑ i, NilpotentActions.rowMultiplier (fun r : W => a i (M.sampleRow t w r.val)) ∘L
        M.windowIncidence t W V ∘L NilpotentActions.rowMultiplier (fun s : V => b i (M.sampleRow t w s.val)) := by
  have he (r : W) (s : V) : M.sampleWeight t w (M.packEdge r.val s.val.1) =
      ∑ i, a i (M.sampleRow t w r.val) * b i (M.sampleRow t w s.val) := by
    rw [M.sampleWeight_eq]
    exact h _ _ _ (M.sampleRow t w s.val).2
  apply ContinuousLinearMap.ext
  intro v
  ext r
  simp only [weightedWindow,windowKernel_apply,he,Complex.ofReal_sum,
    Complex.ofReal_mul,ContinuousLinearMap.sum_apply,WithLp.ofLp_sum,Finset.sum_apply,
    ContinuousLinearMap.comp_apply,rowMultiplier_apply,windowIncidence,windowGraph,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro s _
  split
  · rw [sum_mul]
    exact sum_congr rfl fun i _ => by ring
  · simp

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical InnerProductSpace NNReal ContDiff
namespace NilpotentActions

theorem projection_sum_bound {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
    (P : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X)
    (R : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ Y)
    (A : I → EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X)
    (K : I → ℝ) (e : ℝ) (h : ∀ i, ‖A i - P ∘L A i ∘L R‖ ≤ K i * e) :
    ‖(∑ i, A i) - P ∘L (∑ i, A i) ∘L R‖ ≤ (∑ i, K i) * e := by
  have he : (∑ i, A i) - P ∘L (∑ i, A i) ∘L R = ∑ i, (A i - P ∘L A i ∘L R) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
      map_sum,sum_sub_distrib]
  rw [he,sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => h i)

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
  {B J Q N t : ℕ} {W V : Finset M.IncidenceRow}
local instance weightsIndexFintype : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

theorem rowFactor_bounds (f : M.RealIncidenceRow → ℝ)
    (hf : CutoffFactor (2^d) Prod.fst f) (B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {W : Finset M.IncidenceRow} {J : ℕ}, 0 < J → 2^d ∣ J →
      ∀ (c : W → M.CellIndex J) (r : W → M.RealIncidenceRow),
        (∀ x, r x ∈ M.incidenceCell B J (c x)) →
        ‖NilpotentActions.rowMultiplier (f ∘ r)‖ ≤ C ∧
        ‖NilpotentActions.rowMultiplier (f ∘ M.rowCorner B ∘ c)‖ ≤ C ∧
        ‖NilpotentActions.rowMultiplier (f ∘ r) - NilpotentActions.rowMultiplier (f ∘ M.rowCorner B ∘ c)‖ ≤ C / J := by
  obtain ⟨⟨A,hA⟩,L,hL⟩ := hf
  have hA₀ := (norm_nonneg _).trans (hA 0)
  let K := max A ((L:ℝ)*(1+2*B))
  have hK : 0 ≤ K := hA₀.trans (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro W J hJ hd c r hr
  have hb (p : M.RealIncidenceRow) : ‖f p‖ ≤ K := (hA p).trans (le_max_left _ _)
  refine ⟨rowMultiplier_norm hK (fun i => hb _),rowMultiplier_norm hK (fun i => hb _),
    rowMultiplier_sub (by positivity) (fun i => ?_)⟩
  refine (M.rowCorner_estimate hL hJ hd (hr i)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Uniform in the window, shift and scale. -/
theorem weightedWindow_norm :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {t : ℕ} {W V : Finset M.IncidenceRow}, 0 < t →
      InWindow t W → InWindow t V → ∀ w, ‖M.weightedWindow t w W V‖ ≤ H := by
  obtain ⟨I,hI,a,b,ha,hb,h⟩ := M.cutoff_expansion
  choose A hA using fun i => (ha i).1
  choose R hR using fun i => (hb i).1
  have hA₀ (i) := (norm_nonneg _).trans (hA i 0)
  have hR₀ (i) := (norm_nonneg _).trans (hR i 0)
  refine ⟨∑ i, A i*R i, sum_nonneg (fun i _ => mul_nonneg (hA₀ i) (hR₀ i)),?_⟩
  intro t W V ht hW hV w
  rw [M.weightedWindow_expansion t w W V a b h]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  have h₀ : ‖M.windowIncidence t W V‖ ≤ 1 := windowGraph_norm M.verticalShift ht hW hV
  rw [← one_mul (R i)]
  exact sandwich_norm (rowMultiplier_norm (hA₀ i) fun _ => hA i _) h₀
    (rowMultiplier_norm (hR₀ i) fun _ => hR i _)


def rowEmbedding (r : M.RealIncidenceRow) : M.WindowRealRow :=
  (r.1,(M.verticalRealCoordinates r.2).val.coord)

theorem rowEmbedding_sample (t : ℕ) (ρ : M.Vertical (R := ℝ)) (r : M.IncidenceRow) :
    M.rowEmbedding (M.sampleRow t (M.normalizedRightShift t ρ) r) =
      M.shiftedWindowRow t ρ.val r := by
  obtain ⟨h₁,h₂⟩ := M.shiftedEdge_lattice t ρ (M.packEdge r 0) r.2 (fun _ => rfl)
  exact Prod.ext (congrArg Prod.snd h₁) (congrArg Point.coord h₂)

theorem rowEmbedding_dist (x y : M.RealIncidenceRow) :
    dist (M.rowEmbedding x) (M.rowEmbedding y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,Prod.norm_def,Prod.norm_def]
  refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
  intro i
  by_cases h : i ≠ M.xIndex ∧ i ≠ M.yIndex
  · simpa only [rowEmbedding,verticalRealCoordinates,Equiv.coe_fn_mk,Prod.snd_sub,Pi.sub_apply,
      dif_pos h] using (norm_le_pi_norm (x.2-y.2) (⟨i,h⟩ : M.verticalIndices))
  · simp [rowEmbedding,verticalRealCoordinates,h]

theorem rowEmbedding_bound {B : ℕ} (hB : 0 < B) {J : ℕ} {i : M.CellIndex J}
    {r : M.RealIncidenceRow} (hr : r ∈ M.incidenceCell B J i) :
    ‖M.rowEmbedding r‖ ≤ B := by
  have h := M.incidenceCell_subset hB i hr
  rw [Prod.norm_def]
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_)
  · change ‖r.1‖ ≤ _
    rw [Real.norm_of_nonneg h.1.1]
    exact h.1.2.le.trans (by exact_mod_cast hB)
  intro i
  by_cases hi : i ≠ M.xIndex ∧ i ≠ M.yIndex
  · obtain ⟨hu,hv⟩ := h.2 ⟨i,hi⟩ (Set.mem_univ _)
    simpa only [rowEmbedding,verticalRealCoordinates,Equiv.coe_fn_mk,dif_pos hi,
      Real.norm_eq_abs,abs_le] using (And.intro hu hv.le)
  · simp [rowEmbedding,verticalRealCoordinates,hi]

theorem rowCorner_mem (hB : 0 < B) (hJ : 0 < J) (i : M.CellIndex J) :
    M.rowCorner B i ∈ M.incidenceCell B J i := by
  refine ⟨⟨le_rfl,horizontalKnot_lt hJ _⟩,fun k _ => ⟨le_rfl,?_⟩⟩
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left (horizontalKnot_lt hJ _) (by positivity)) _

theorem windowApprox_sample (hB : 0 < B) (hJ : 0 < J) (t : ℕ)
    (ρ : M.Vertical (R := ℝ)) (c : W → M.CellIndex J)
    (hr : ∀ r : W, M.sampleRow t (M.normalizedRightShift t ρ) r.val ∈ M.incidenceCell B J (c r)) :
    M.WindowApprox t ρ.val B (1+2*B) J W ((M.rowEmbedding ∘ M.rowCorner B) ∘ c) := by
  intro r
  rw [← M.rowEmbedding_sample]
  refine ⟨M.rowEmbedding_bound hB (hr r),M.rowEmbedding_bound hB (M.rowCorner_mem hB hJ _),?_⟩
  exact (M.rowEmbedding_dist _ _).trans (M.rowCorner_dist (hr r))


theorem weighted_projection_bound (B : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {t Q J N : ℕ}, 0 < t → 0 < J → 2^d ∣ J →
      ∀ {w : M.CutoffVertical} {W V : Finset M.IncidenceRow}
        {cX : W → M.CellIndex J} {cY : V → M.CellIndex J},
        InWindow t W → InWindow t V →
        (∀ r : W, M.sampleRow t w r.val ∈ M.incidenceCell B J (cX r)) →
        (∀ s : V, M.sampleRow t w s.val ∈ M.incidenceCell B J (cY s)) →
        ∀ {ε : ℝ}, 0 ≤ ε →
        ‖(1 - M.localProjection Q N cX) ∘L M.windowIncidence t W V‖ +
          ‖M.windowIncidence t W V ∘L (1 - M.localProjection Q N cY)‖ ≤ ε →
        ‖M.weightedWindow t w W V -
          M.localProjection Q N cX ∘L M.weightedWindow t w W V ∘L M.localProjection Q N cY‖ ≤
          K * (ε + 1/J) := by
  obtain ⟨I,hI,a,b,ha,hb,h⟩ := M.cutoff_expansion
  choose A hA hA' using fun i => M.rowFactor_bounds (a i) (ha i) B
  choose R hR hR' using fun i => M.rowFactor_bounds (b i) (hb i) B
  refine ⟨∑ i, 4*A i*R i, sum_nonneg (fun i _ => mul_nonneg
    (mul_nonneg (by norm_num) (hA i)) (hR i)),?_⟩
  intro t Q J N ht hJ hd w W V cX cY hW hV hr hs ε hε hT
  rw [M.weightedWindow_expansion t w W V a b h]
  apply projection_sum_bound
  intro i
  obtain ⟨_,ha₀,ha₁⟩ := hA' i hJ hd cX (fun r => M.sampleRow t w r.val) hr
  obtain ⟨hb₀,_,hb₁⟩ := hR' i hJ hd cY (fun s => M.sampleRow t w s.val) hs
  have h₀ : ‖M.windowIncidence t W V‖ ≤ 1 := windowGraph_norm M.verticalShift ht hW hV
  have h₁ := weighted_sandwich_projection h₀ (M.localRange Q N cX) (M.localRange Q N cY)
    ha₀ hb₀ ha₁ hb₁
    (fun _ hv => rowMultiplier_cell Q N cX (M.localRow W) (a i ∘ M.rowCorner B) hv)
    (fun _ hv => rowMultiplier_cell Q N cY (M.localRow V) (b i ∘ M.rowCorner B) hv) hT
  refine h₁.trans ?_
  have hp := mul_nonneg (mul_nonneg (hA i) (hR i)) hε
  rw [show 4*A i*R i*(ε+1/(J:ℝ)) =
    2*(A i/J*R i + A i*ε*R i + A i*(R i/J)) + 2*(A i*R i*ε) by ring]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) hp)

end GradedModel

theorem incidence_power_ratio {x : ℝ} (hx : 1 ≤ x) {δ : ℝ} (hδ : δ ≤ 1)
    {m n : ℕ} (hm : m + 1 ≤ n) :
    x^m / x^n ≤ x^(-δ) := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg hδ))
  rw [Real.rpow_neg_one,← one_div,div_le_div_iff₀ (pow_pos hp n) hp,one_mul,← pow_succ]
  exact pow_le_pow_right₀ hx hm

theorem projection_rate {x c E : ℝ} (hx : 1 ≤ x) (hE : 0 ≤ E)
    {m n : ℕ} (hm : m + 1 ≤ n) :
    E * (x^(-c) + x^m/x^n) + 1/x^n ≤ (2*E+1) * x^(-(min c 1)) := by
  have h₁ := Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg (min_le_left c (1:ℝ)))
  have h₂ := incidence_power_ratio hx (min_le_right c (1:ℝ)) hm
  have h₃ := incidence_power_ratio hx (min_le_right c (1:ℝ)) (show 0 + 1 ≤ n by omega)
  rw [pow_zero] at h₃
  exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hE) h₃).trans_eq (by ring)

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

local instance weightsIndexFintype' : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

/-- Restoring the cutoff costs an additional factor of order 1/J.
The constants work for every window, shift and mesh exponent. -/
theorem weighted_projection
    (ψ : ℝ → ℝ) (hψd : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ ψ x)
    (h1 : ∀ x, |x| ≤ 1 → ψ x = 1)
    {B : ℝ} (hB : 1 ≤ B) (hψS : ∀ x, B < |x| → ψ x = 0)
    (ρ : (M.Index → ℝ) → ℝ) (H Nρ : ℝ≥0) (hρd : ContDiff ℝ 1 ρ)
    (hρL : LipschitzWith H ρ) (hρ : ∀ x, 0 ≤ ρ x) (hρN : ∀ x, ‖ρ x‖ ≤ Nρ)
    (hρM : (∫ x, ρ x) = 1) {F : ℝ} (hF : 1 ≤ F) (hρS : ∀ x, F < ‖x‖ → ρ x = 0)
    {U R D : ℝ} (hU : 0 ≤ U) (hR : 1 ≤ R) (hD : 0 ≤ D) (Z : ℕ) :
    ∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∃ E ≥ (0 : ℝ),
      ∀ {Q t J N p : ℕ}, 2 ≤ Q → 0 < t → C*(Q : ℝ)^C ≤ t → 0 < J → 0 < N →
      M.windowProfileExponent + 1 ≤ p → J = Q^p → 2^d ∣ J →
      ∀ {w : M.CutoffVertical} {σ : M.Point ℝ} {W V : Finset M.IncidenceRow}
        {cX : W → M.CellIndex J} {cY : V → M.CellIndex J}
        {a b : M.CellIndex J → M.WindowRealRow},
        InWindow t W → InWindow t V →
        (W.card : ℝ) ≤ U*(t : ℝ)^(M.homogeneousDimension-1) →
        (V.card : ℝ) ≤ U*(t : ℝ)^(M.homogeneousDimension-1) →
        M.WindowApprox t σ R D J W (a ∘ cX) → M.WindowApprox t σ R D J V (b ∘ cY) →
        (∀ r : W, M.sampleRow t w r.val ∈ M.incidenceCell Z J (cX r)) →
        (∀ s : V, M.sampleRow t w s.val ∈ M.incidenceCell Z J (cY s)) →
        ‖M.weightedWindow t w W V -
          M.localProjection Q N cX ∘L M.weightedWindow t w W V ∘L M.localProjection Q N cY‖ ≤
          E * (Q:ℝ)^(-(min c 1)) := by
  obtain ⟨c,hc,C,hC,E,hE,he⟩ := M.unweighted_projection ψ hψd hψ h1 hB hψS
    ρ H Nρ hρd hρL hρ hρN hρM hF hρS hU hR hD
  obtain ⟨K,hK,hk⟩ := M.weighted_projection_bound Z
  refine ⟨c,hc,C,hC,K*(2*E+1),by positivity,?_⟩
  intro Q t J N p hQ ht hqt hJ hN hp hq hd w σ W V cX cY a b hW hV hw hv ha hb hr hs
  have hT := he (cX := cX) (cY := cY) (a := a) (b := b) hQ ht hqt hJ hN hW hV hw hv ha hb
  refine (hk ht hJ hd hW hV hr hs (by positivity) hT).trans ?_
  rw [mul_assoc,hq,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left (projection_rate (by exact_mod_cast (show 1 ≤ Q by omega)) hE hp) hK

/-- For the normalized right shift the cell labels already supply the
representatives for the profile estimate. -/
theorem weighted_projection_cells
    (ψ : ℝ → ℝ) (hψd : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ ψ x)
    (h1 : ∀ x, |x| ≤ 1 → ψ x = 1)
    {B : ℝ} (hB : 1 ≤ B) (hψS : ∀ x, B < |x| → ψ x = 0)
    (ρ : (M.Index → ℝ) → ℝ) (H Nρ : ℝ≥0) (hρd : ContDiff ℝ 1 ρ)
    (hρL : LipschitzWith H ρ) (hρ : ∀ x, 0 ≤ ρ x) (hρN : ∀ x, ‖ρ x‖ ≤ Nρ)
    (hρM : (∫ x, ρ x) = 1) {F : ℝ} (hF : 1 ≤ F) (hρS : ∀ x, F < ‖x‖ → ρ x = 0)
    {U : ℝ} (hU : 0 ≤ U) {Z : ℕ} (hZ : 0 < Z) :
    ∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∃ E ≥ (0 : ℝ),
      ∀ {Q t J N p : ℕ}, 2 ≤ Q → 0 < t → C*(Q : ℝ)^C ≤ t → 0 < J → 0 < N →
      M.windowProfileExponent + 1 ≤ p → J = Q^p → 2^d ∣ J →
      ∀ {σ : M.Vertical (R := ℝ)} {W V : Finset M.IncidenceRow}
        {cX : W → M.CellIndex J} {cY : V → M.CellIndex J},
        InWindow t W → InWindow t V →
        (W.card : ℝ) ≤ U*(t : ℝ)^(M.homogeneousDimension-1) →
        (V.card : ℝ) ≤ U*(t : ℝ)^(M.homogeneousDimension-1) →
        (∀ r : W, M.sampleRow t (M.normalizedRightShift t σ) r.val ∈ M.incidenceCell Z J (cX r)) →
        (∀ s : V, M.sampleRow t (M.normalizedRightShift t σ) s.val ∈ M.incidenceCell Z J (cY s)) →
        ‖M.weightedWindow t (M.normalizedRightShift t σ) W V -
          M.localProjection Q N cX ∘L M.weightedWindow t (M.normalizedRightShift t σ) W V ∘L M.localProjection Q N cY‖ ≤
          E * (Q:ℝ)^(-(min c 1)) := by
  have hZ' : (1:ℝ) ≤ Z := by exact_mod_cast hZ
  obtain ⟨c,hc,C,hC,E,hE,he⟩ := M.weighted_projection ψ hψd hψ h1 hB hψS
    ρ H Nρ hρd hρL hρ hρN hρM hF hρS hU hZ' (show 0 ≤ (1:ℝ)+2*Z by positivity) Z
  refine ⟨c,hc,C,hC,E,hE,?_⟩
  intro Q t J N p hQ ht hqt hJ hN hp hq hd σ W V cX cY hW hV hw hv hr hs
  exact he hQ ht hqt hJ hN hp hq hd hW hV hw hv
    (M.windowApprox_sample hZ hJ t σ cX hr) (M.windowApprox_sample hZ hJ t σ cY hs) hr hs

end GradedModel

end NilpotentActions
end

noncomputable section
open scoped Classical
namespace NilpotentActions

theorem mesh_divides {Q J t d p : ℕ} (hp : d ≤ p) (hQ : 2 ≤ Q)
    (hqd : ∃ a : ℕ, Q = 2^a) (htd : ∃ b : ℕ, t = 2^b)
    (hJ : J = Q^p) (ht : J ≤ t) :
    2^d ∣ J ∧ J ∣ t := by
  obtain ⟨a,rfl⟩ := hqd
  obtain ⟨b,rfl⟩ := htd
  subst J
  rw [← pow_mul] at ht ⊢
  have ha : 1 ≤ a := by
    by_contra! h
    simp [show a = 0 by omega] at hQ
  exact ⟨pow_dvd_pow _ (hp.trans (by simpa using Nat.mul_le_mul_right p ha)),
    pow_dvd_pow _ ((pow_le_pow_iff_right₀ (show 1 < (2 : ℕ) by decide)).mp ht)⟩

theorem tensor_ratio {x t δ A : ℝ} {e q : ℕ} (hx : 1 ≤ x) (hδ : δ ≤ 1)
    (ht : x^q ≤ t) (hA : 0 ≤ A) (h : e+1 ≤ q) :
    A*x^e/t ≤ A*x^(-δ) := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_left (by positivity)
    (pow_pos hp q) ht).trans (incidence_power_ratio hx hδ h)) hA

/-- Numeric hypotheses and conclusions for one scale.
Here R is the number of retained characters, bounded by Q^n.
The Gram and entry constants G and E are fixed before the window. -/
structure TensorScale (d m n s p Q t J : ℕ) (c C G E : ℝ) : Prop where
  mesh : J = Q^p
  alignment : 2^d ∣ J
  divides : J ∣ t
  mesh_pos : 0 < J
  time_pos : 0 < t
  large : C*(Q:ℝ)^C ≤ t
  residues : Q^2 ≤ t
  fine : (Q:ℝ)^2 * J ≤ t
  profile : (Q:ℝ)^m/J ≤ (Q:ℝ)^(-(min c 1))
  gramScale : ∀ R : ℕ, R ≤ Q^n → max 1 (4*G)*(R:ℝ)*(Q:ℝ)^2*J ≤ t
  gram : ∀ R : ℕ, R ≤ Q^n →
    G*(R:ℝ)*(Q:ℝ)^2*J/t ≤ 1/4 ∧
      G*(R:ℝ)*(Q:ℝ)^2*J/t ≤ G*(Q:ℝ)^(-(min c 1))
  entries : E*(Q:ℝ)^(n+2)*(J:ℝ)^(2*s)/t ≤ E*(Q:ℝ)^(-(min c 1))

/-- A single choice of mesh and separation exponents handles all the
thresholds of the profile, Gram and entry estimates. -/
theorem tensor_parameters (d m n s : ℕ) {c C G E : ℝ}
    (hc : 0 < c) (hC : 1 ≤ C) (hG : 0 ≤ G) (hE : 0 ≤ E) :
    ∃ p q : ℕ, ∃ D : ℝ, 1 ≤ D ∧ d ≤ p ∧ m+2 ≤ p ∧
      C ≤ (q:ℝ) ∧ n+3+2*s*p ≤ q ∧ 0 < min c 1 ∧
      ∀ {Q t : ℕ}, 2 ≤ Q → (∃ a : ℕ, Q = 2^a) → (∃ b : ℕ, t = 2^b) →
        D*(Q:ℝ)^q ≤ t → TensorScale d m n s p Q t (Q^p) c C G E := by
  let p := max d (m+2)
  let q := max ⌈C⌉₊ (n+3+2*s*p+p)
  let D := max C (4*G)
  have hp₁ : d ≤ p := le_max_left _ _
  have hp₂ : m+2 ≤ p := le_max_right _ _
  have hq : n+3+2*s*p+p ≤ q := le_max_right _ _
  have hqC : C ≤ (q:ℝ) := (Nat.le_ceil C).trans (by
    exact_mod_cast (le_max_left ⌈C⌉₊ (n+3+2*s*p+p)))
  have hD : 1 ≤ D := hC.trans (le_max_left _ _)
  refine ⟨p,q,D,hD,hp₁,hp₂,hqC,by omega,lt_min hc zero_lt_one,?_⟩
  intro Q t hQ hqd htd ht
  have hx : 1 ≤ (Q:ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have hQ₀ : 0 < Q := by omega
  have htq : (Q:ℝ)^q ≤ t := (le_mul_of_one_le_left (by positivity) hD).trans ht
  have hpow {e : ℕ} (he : e ≤ q) : (Q:ℝ)^e ≤ t :=
    (pow_le_pow_right₀ hx he).trans htq
  have hjt : Q^p ≤ t := by exact_mod_cast hpow (show p ≤ q by omega)
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) hjt
  obtain ⟨hd,hjt'⟩ := mesh_divides hp₁ hQ hqd htd rfl hjt
  have hmul (R : ℕ) (hR : R ≤ Q^n) (A : ℝ) (hA : 0 ≤ A) :
      A*(R:ℝ)*(Q:ℝ)^2*((Q^p:ℕ):ℝ) ≤ A*(Q:ℝ)^(n+2+p) := by
    rw [Nat.cast_pow,pow_add,pow_add,mul_assoc A,mul_assoc A]
    have hr : (R:ℝ) ≤ (Q:ℝ)^n := by exact_mod_cast hR
    gcongr
  have hgram (R : ℕ) (hR : R ≤ Q^n) :
      max 1 (4*G)*(R:ℝ)*(Q:ℝ)^2*((Q^p:ℕ):ℝ) ≤ t := by
    refine (hmul R hR _ (le_trans zero_le_one (le_max_left _ _))).trans
      (le_trans ?_ ht)
    exact mul_le_mul (max_le hD (le_max_right _ _))
      (pow_le_pow_right₀ hx (by omega)) (by positivity) (zero_le_one.trans hD)
  refine ⟨rfl,hd,hjt',by positivity,ht₀,?_,?_,?_,?_,hgram,?_,?_⟩
  · refine le_trans ?_ ht
    have h := Real.rpow_le_rpow_of_exponent_le hx hqC
    rw [Real.rpow_natCast] at h
    exact mul_le_mul (le_max_left _ _) h (by positivity) (zero_le_one.trans hD)
  · exact_mod_cast hpow (show 2 ≤ q by omega)
  · rw [Nat.cast_pow,← pow_add]
    exact hpow (by omega)
  · rw [Nat.cast_pow]
    exact incidence_power_ratio hx (min_le_right _ _) (by omega)
  · intro R hR
    constructor
    · have hb : 4*G*(R:ℝ)*(Q:ℝ)^2*((Q^p:ℕ):ℝ) ≤ t := by
        refine le_trans ?_ (hgram R hR)
        gcongr
        exact le_max_right _ _
      rw [div_le_iff₀ (by positivity)]
      linarith only [hb]
    · exact (div_le_div_of_nonneg_right (hmul R hR G hG) (by positivity)).trans
        (tensor_ratio hx (min_le_right _ _) htq hG (by omega))
  · rw [Nat.cast_pow,← pow_mul,mul_assoc,← pow_add]
    apply tensor_ratio hx (min_le_right _ _) htq hE
    rw [mul_comm p]
    omega

theorem TensorScale.synthesis {d m n s p Q t J N : ℕ} {c C G E : ℝ}
    (h : TensorScale d m n s p Q t J c C G E) (hG : 0 ≤ G)
    {X D ι : Type*} [Fintype X] [Fintype D] [Fintype ι]
    (hR : Fintype.card (RetainedLabel ι Q) ≤ Q^n)
    {a : X → D} {z : X → ι → ℤ} (hN : 0 < N)
    (ha : ∀ i, (synthesisFiber a i).card = N)
    (hz : CellFrequencies a z N J t G) :
    let L := incidenceSynthesis Q N a z
    ‖L.adjoint ∘L L - 1‖ ≤ G*(Q:ℝ)^(-(min c 1)) ∧
      ‖L.adjoint ∘L L - 1‖ ≤ 1/4 ∧ ‖L‖ ≤ 2 := by
  let r := Nat.factorial Q
  let : NeZero r := ⟨(Nat.factorial_pos _).ne'⟩
  have hr (i : Fin Q) : i.val+1 ∣ r := Nat.dvd_factorial (Nat.succ_pos _) i.isLt
  let freq : RetainedLabel ι Q → ι → ZMod r := retainedFrequency r
  have ho (i : RetainedLabel ι Q) : addOrderOf (freq i) ≤ Q :=
    (retainedFrequency_order hr i).trans_le i.1.isLt
  obtain ⟨h₁,h₂,h₃⟩ := synthesis_gram a z freq hG h.time_pos hN ha
    (retainedFrequency_injective hr) ho hz (h.gramScale _ hR)
  dsimp only [incidenceSynthesis]
  rw [retainedCharacter_common hr z]
  exact ⟨h₁.trans (h.gram _ hR).2,h₁.trans h₂,h₃⟩

end NilpotentActions
end

noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace Classical NNReal ContDiff
namespace NilpotentActions

theorem op_comp_bound {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {A : Y →L[ℂ] X} {B : Z →L[ℂ] Y}
    {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A ∘L B‖ ≤ a*b :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem tensor_replace {X Y D : Type*} [Fintype X] [Fintype Y] [Fintype D]
    (L : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ X)
    (R : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ Y)
    (A : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X)
    (B : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ D)
    {u v e H : ℝ} (hL : ‖L‖ ≤ 2) (hR : ‖R‖ ≤ 2) (hA : ‖A‖ ≤ H)
    (hgL : ‖L.adjoint ∘L L - 1‖ ≤ e) (hgR : ‖R.adjoint ∘L R - 1‖ ≤ e)
    (hu : ‖A - L.toLinearMap.range.starProjection ∘L A ∘L
      R.toLinearMap.range.starProjection‖ ≤ u)
    (hv : ‖L.adjoint ∘L A ∘L R - B‖ ≤ v) :
    ‖A - L ∘L B ∘L R.adjoint‖ ≤ u + 5 * e * H + 4 * v := by
  let P := L.toLinearMap.range.starProjection
  let Q := R.toLinearMap.range.starProjection
  have hL' : ‖L.adjoint‖ ≤ 2 := (ContinuousLinearMap.adjoint.norm_map L).trans_le hL
  have hR' : ‖R.adjoint‖ ≤ 2 := (ContinuousLinearMap.adjoint.norm_map R).trans_le hR
  have he : A - L ∘L B ∘L R.adjoint = (A - P ∘L A ∘L Q) +
      (P - L ∘L L.adjoint) ∘L A ∘L Q +
      (L ∘L L.adjoint) ∘L A ∘L (Q - R ∘L R.adjoint) +
      L ∘L (L.adjoint ∘L A ∘L R - B) ∘L R.adjoint := by
    apply ContinuousLinearMap.ext
    intro x
    simp
    <;> abel
  rw [he]
  have h₁ := op_comp_bound (near_isometry_projection L hgL)
    (op_comp_bound hA (projection_remove_norm R.toLinearMap.range).1)
  have h₂ := op_comp_bound (op_comp_bound hL hL')
    (op_comp_bound hA (near_isometry_projection R hgR))
  have h₃ := op_comp_bound hL (op_comp_bound hv hR')
  exact ((norm_add_le _ _).trans <| add_le_add
    ((norm_add_le _ _).trans <| add_le_add
      ((norm_add_le _ _).trans (add_le_add hu h₁)) h₂) h₃).trans_eq (by ring)

theorem chart_synthesis_norm {X D ι : Type*} [Fintype X] [Fintype D] [Fintype ι]
    (e : IntegralRowChart ι) (Q N : ℕ) (a : X → D) (z : X → ι → ℤ) :
    ‖incidenceSynthesis Q N a (e.integer ∘ z)‖ ≤ ‖incidenceSynthesis Q N a z‖ := by
  rw [e.synthesis_chart]
  have hu : ‖e.onCells D Q‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [e.onCells_isometry,one_mul]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hu)


end NilpotentActions
end

noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace Classical NNReal ContDiff
namespace NilpotentActions
namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {B t Q J N : ℕ} {W V : Finset M.IncidenceRow}
local instance tensorIndexFintype : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

/-- The two sampled windows cover the supported edges. Both real-cell
partitions have N points per cell and the stated residue frequencies. -/
structure TensorWindow (B t N : ℕ) (U G : ℝ) (σ : M.Vertical (R := ℝ))
    (a : W → M.CellIndex J) (b : V → M.CellIndex J) : Prop where
  nonempty : 0 < N
  shift : ‖M.normalizedRightShift t σ‖ ≤ 1
  left : InWindow t W
  right : InWindow t V
  leftCard : (W.card:ℝ) ≤ U*(t:ℝ)^(M.homogeneousDimension-1)
  rightCard : (V.card:ℝ) ≤ U*(t:ℝ)^(M.homogeneousDimension-1)
  leftCell : ∀ r : W, M.sampleRow t (M.normalizedRightShift t σ) r.val ∈ M.incidenceCell B J (a r)
  rightCell : ∀ s : V, M.sampleRow t (M.normalizedRightShift t σ) s.val ∈ M.incidenceCell B J (b s)
  covers : M.CoversEdges B t (M.normalizedRightShift t σ) a b
  normal : (t:ℝ) * N * Fintype.card (M.CellIndex J) =
    volume.real (M.incidenceCube B) * (t:ℝ)^M.homogeneousDimension
  leftCount : ∀ i, (synthesisFiber a i).card = N
  rightCount : ∀ i, (synthesisFiber b i).card = N
  leftFreq : CellFrequencies a (M.localRow W) N J t G
  rightFreq : CellFrequencies b (M.localRow V) N J t G

def physicalSynthesis (first : Bool) (g : M.Point ℤ) (Q N : ℕ) (a : W → M.CellIndex J) :=
  incidenceSynthesis Q N a ((M.physicalChart first g).integer ∘ M.localRow W)

def localModel (B Q N : ℕ) (a : W → M.CellIndex J) (b : V → M.CellIndex J) :=
  M.sampledModel B Q J N a b (M.localRow W) (M.localRow V)

theorem physicalSynthesis_model (g : M.Point ℤ) (B Q N : ℕ)
    (a : W → M.CellIndex J) (b : V → M.CellIndex J) :
    M.physicalSynthesis true g Q N a ∘L M.physicalModel g B Q J ∘L
      (M.physicalSynthesis false g Q N b).adjoint = M.localModel B Q N a b :=
  M.physical_conjugation g B Q J N a b _ _

structure TensorAccuracy (B Q t N : ℕ) (σ : M.Vertical (R := ℝ))
    (a : W → M.CellIndex J) (b : V → M.CellIndex J) (E : ℝ) : Prop where
  leftNorm : ‖M.localSynthesis Q N a‖ ≤ 2
  rightNorm : ‖M.localSynthesis Q N b‖ ≤ 2
  leftGram : ‖(M.localSynthesis Q N a).adjoint ∘L M.localSynthesis Q N a - 1‖ ≤ 1/4
  rightGram : ‖(M.localSynthesis Q N b).adjoint ∘L M.localSynthesis Q N b - 1‖ ≤ 1/4
  error : ‖M.weightedWindow t (M.normalizedRightShift t σ) W V - M.localModel B Q N a b‖ ≤ E

theorem TensorAccuracy.physical {σ : M.Vertical (R := ℝ)} {E : ℝ}
    {a : W → M.CellIndex J} {b : V → M.CellIndex J}
    (h : M.TensorAccuracy B Q t N σ a b E) (g : M.Point ℤ) :
    ‖M.physicalSynthesis true g Q N a‖ + ‖M.physicalSynthesis false g Q N b‖ ≤ 4 ∧
    ‖M.weightedWindow t (M.normalizedRightShift t σ) W V -
      M.physicalSynthesis true g Q N a ∘L M.physicalModel g B Q J ∘L
        (M.physicalSynthesis false g Q N b).adjoint‖ ≤ E := by
  rw [M.physicalSynthesis_model]
  refine ⟨?_,h.error⟩
  exact (add_le_add
    ((chart_synthesis_norm (M.physicalChart true g) Q N a (M.localRow W)).trans h.leftNorm)
    ((chart_synthesis_norm (M.physicalChart false g) Q N b (M.localRow V)).trans h.rightNorm)).trans_eq
      (by norm_num)

end GradedModel

end NilpotentActions
end

noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace Classical NNReal ContDiff
namespace NilpotentActions
namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]
local instance tensorMainIndexFintype : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

/-- Uniform over the two row windows and their common right shift.
TensorAccuracy.physical transports the estimate to the physical basis. -/
theorem tensor_error
    (ψ : ℝ → ℝ) (hψd : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ ψ x)
    (h1 : ∀ x, |x| ≤ 1 → ψ x = 1)
    {B : ℝ} (hB : 1 ≤ B) (hψS : ∀ x, B < |x| → ψ x = 0)
    (ρ : (M.Index → ℝ) → ℝ) (H Nρ : ℝ≥0) (hρd : ContDiff ℝ 1 ρ)
    (hρL : LipschitzWith H ρ) (hρ : ∀ x, 0 ≤ ρ x) (hρN : ∀ x, ‖ρ x‖ ≤ Nρ)
    (hρM : (∫ x, ρ x) = 1) {F : ℝ} (hF : 1 ≤ F) (hρS : ∀ x, F < ‖x‖ → ρ x = 0)
    {U G : ℝ} (hU : 0 ≤ U) (hG : 0 ≤ G) {Z : ℕ} (hZ : M.IsIncidenceRadius Z) :
    ∃ p q : ℕ, ∃ δ > (0:ℝ), ∃ D ≥ (1:ℝ), ∃ K ≥ (0:ℝ), 0 < p ∧ 0 < q ∧
      ∀ {Q t J N : ℕ}, 2 ≤ Q → (∃ a : ℕ, Q = 2^a) → (∃ b : ℕ, t = 2^b) →
        D*(Q:ℝ)^q ≤ t → J = Q^p →
      ∀ {σ : M.Vertical (R := ℝ)} {W V : Finset M.IncidenceRow}
        {a : W → M.CellIndex J} {b : V → M.CellIndex J},
        M.TensorWindow Z t N U G σ a b →
        M.TensorAccuracy Z Q t N σ a b (K*(Q:ℝ)^(-δ)) := by
  obtain ⟨c,hc,C,hC,P,hP,proj⟩ := M.weighted_projection_cells ψ hψd hψ h1 hB hψS
    ρ H Nρ hρd hρL hρ hρN hρM hF hρS hU hZ.1
  obtain ⟨A,hA,anorm⟩ := M.weightedWindow_norm
  obtain ⟨E,hE,entry⟩ := M.retained_entries hZ
  let m := M.windowProfileExponent
  let n := Fintype.card M.verticalIndices + 2
  let s := Fintype.card M.verticalIndices + 1
  obtain ⟨p,q,D,hD,_,hp,_,hq,hδ,hs⟩ := tensor_parameters d m n s hc hC hG hE
  refine ⟨p,q,min c 1,hδ,D,hD,P+5*G*A+4*E,by positivity,by omega,by omega,?_⟩
  intro Q t J N hQ hqd htd hqt hJ σ W V a b h
  subst J
  have hscale := hs hQ hqd htd hqt
  have hcard := M.incidenceLabel_card Q
  obtain ⟨l,l',l₀⟩ := hscale.synthesis hG hcard h.nonempty h.leftCount h.leftFreq
  obtain ⟨r,r',r₀⟩ := hscale.synthesis hG hcard h.nonempty h.rightCount h.rightFreq
  refine ⟨l₀,r₀,l',r',?_⟩
  have hu := proj hQ hscale.time_pos hscale.large hscale.mesh_pos h.nonempty
    (show M.windowProfileExponent+1 ≤ p by omega) rfl hscale.alignment
    h.left h.right h.leftCard h.rightCard h.leftCell h.rightCell
  have hv := (entry hscale.residues hscale.mesh_pos h.shift h.covers h.normal).trans hscale.entries
  have ht := anorm hscale.time_pos h.left h.right (M.normalizedRightShift t σ)
  refine (tensor_replace (M.localSynthesis Q N a) (M.localSynthesis Q N b)
    (M.weightedWindow t (M.normalizedRightShift t σ) W V) (M.coefficientModel Z Q (Q^p))
    l₀ r₀ ht l r hu hv).trans_eq ?_
  ring

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

theorem child_count {X D C : Type*} [Fintype X] [Fintype D]
    {a : X → C} {b : X → D} {p : D → C} {n N : ℕ}
    (hc : ∀ x, p (b x) = a x)
    (ha : ∀ i, (synthesisFiber a i).card = n) (hb : ∀ i, (synthesisFiber b i).card = N)
    (i : C) : (synthesisFiber p i).card * N = n := by
  have he : (synthesisFiber p i).biUnion (synthesisFiber b) = synthesisFiber a i := by
    ext x
    simp [synthesisFiber,hc]
  rw [← ha i,← he,card_biUnion]
  · simp [hb]
  · intro j _ l _ h
    exact disjoint_left.mpr fun x hx hy =>
      h (((mem_filter.mp hx).2).symm.trans (mem_filter.mp hy).2)

def retainedInclusion (ι : Type*) {q Q : ℕ} (hq : q ≤ Q) :
    RetainedLabel ι q ↪ RetainedLabel ι Q where
  toFun i := ⟨i.1.castLE hq,i.2⟩
  inj' := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    have he : i = j := Fin.ext (congrArg (fun z => z.1.val) h)
    subst j
    have hu : u = v := eq_of_heq (Sigma.mk.inj h).2
    rw [hu]

section Copy
variable {C D I J : Type*} [Fintype C] [Fintype D] [Fintype I] [Fintype J]
  (p : D → C) (e : I ↪ J) (k : ℕ)

def cellCopy :=
  cellSynthesis k (fun z : D × J => p z.1) (fun (i : I) z => if e i = z.2 then 1 else 0)

theorem cellCopy_apply (v : EuclideanSpace ℂ (C × I)) (d : D) (j : J) :
    cellCopy p e k v (d,j) = (Real.sqrt k:ℂ)⁻¹ * ∑ i, if e i = j then v (p d,i) else 0 := by
  simp [cellCopy,cellSynthesis_apply,ite_mul]

theorem cellCopy_old (v : EuclideanSpace ℂ (C × I)) (d : D) (i : I) :
    cellCopy p e k v (d,e i) = (Real.sqrt k:ℂ)⁻¹ * v (p d,i) := by
  simp [cellCopy_apply,e.injective.eq_iff]

theorem cellCopy_adjoint (v : EuclideanSpace ℂ (D × J)) (c : C) (i : I) :
    (cellCopy p e k).adjoint v (c,i) =
      (Real.sqrt k:ℂ)⁻¹ * ∑ d ∈ synthesisFiber p c, v (d,e i) := by
  rw [cellCopy,cellSynthesis_adjoint,synthesisFiber,sum_filter,Fintype.sum_prod_type]
  congr 1
  rw [synthesisFiber,sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases h : p d = c <;> simp [h,ite_mul,apply_ite star]

theorem cellCopy_constant (hc : ∀ c, (synthesisFiber p c).card = k)
    (v : EuclideanSpace ℂ J) :
    ∃ w : EuclideanSpace ℂ I,
      (cellCopy p e k).adjoint (constantCells D v) = constantCells C w := by
  refine ⟨WithLp.toLp 2 (fun i => (Real.sqrt k:ℂ)⁻¹ * k * v (e i)),?_⟩
  ext ⟨c,i⟩
  simp [cellCopy_adjoint,constantCells,hc,mul_assoc]

theorem cellCopy_isometry (hk : 0 < k) (hc : ∀ c, (synthesisFiber p c).card = k)
    (v : EuclideanSpace ℂ (C × I)) : ‖cellCopy p e k v‖ = ‖v‖ := by
  have h : (cellCopy p e k).adjoint ∘L cellCopy p e k = 1 := by
    apply ContinuousLinearMap.ext
    intro u
    ext ⟨c,i⟩
    rw [ContinuousLinearMap.comp_apply,cellCopy_adjoint]
    have he (d) (hd : d ∈ synthesisFiber p c) :
        cellCopy p e k u (d,e i) = (Real.sqrt k:ℂ)⁻¹ * u (c,i) := by
      rw [cellCopy_old,(mem_filter.mp hd).2]
    rw [sum_congr rfl he,sum_const,hc,nsmul_eq_mul]
    change (Real.sqrt k:ℂ)⁻¹ * (k*((Real.sqrt k:ℂ)⁻¹*u (c,i))) = u (c,i)
    have h₀ : (Real.sqrt k:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (show 0 < (k:ℝ) by positivity)).ne'
    have hs : (Real.sqrt k:ℂ)^2 = k := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg k)
    field_simp
    rw [hs]
  exact ((cellCopy p e k).norm_map_iff_adjoint_comp_self.mpr h) v

end Copy

theorem cellCopy_synthesis {X D C ι : Type*} [Fintype X] [Fintype D] [Fintype C] [Fintype ι]
    {q Q N n k : ℕ} (hq : q ≤ Q) (hn : k * N = n) (p : D → C)
    (a : X → C) (b : X → D) (hc : ∀ x, p (b x) = a x) (z : X → ι → ℤ) :
    incidenceSynthesis Q N b z ∘L cellCopy p (retainedInclusion ι hq) k =
      incidenceSynthesis q n a z := by
  apply ContinuousLinearMap.ext
  intro v
  ext x
  have hs : (Real.sqrt N:ℂ)⁻¹ * (Real.sqrt k:ℂ)⁻¹ = (Real.sqrt n:ℂ)⁻¹ := by
    rw [← hn,Nat.cast_mul,Real.sqrt_mul (by positivity),Complex.ofReal_mul,mul_inv_rev]
  rw [ContinuousLinearMap.comp_apply,incidenceSynthesis,incidenceSynthesis,cellSynthesis_apply,
    cellSynthesis_apply,← hs,mul_assoc]
  congr 1
  simp only [cellCopy_apply,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq,if_pos (mem_univ _),hc]
  exact mul_left_comm _ _ _

namespace GradedModel

variable {d : ℕ} (M : GradedModel d)

theorem cellParent {B j J : ℕ} (hB : 0 < B) (hj : 0 < j) (hJ : 0 < J) (hd : j ∣ J) :
    ∃ p : M.CellIndex J → M.CellIndex j,
      ∀ i, M.incidenceCell B J i ⊆ M.incidenceCell B j (p i) := by
  have h (i : Fin J) : ∃ l : Fin j, signCell J i ⊆ signCell j l := by
    obtain ⟨l,hl,hs⟩ := signCell_nested hj hJ hd i.isLt
    exact ⟨⟨l,hl⟩,hs⟩
  choose f hf using h
  refine ⟨fun i => (f i.1, f ∘ i.2), fun i _ hx => ⟨hf _ hx.1,fun u hu => ?_⟩⟩
  exact (verticalCellInterval_iff hB _ _).mpr
    (hf _ ((verticalCellInterval_iff hB _ _).mp (hx.2 u hu)))

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {X Y D C I J : Type*} [Fintype X] [Fintype Y] [Fintype D] [Fintype C]
  [Fintype I] [Fintype J]

theorem tensor_remove_synthesis
    (L : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ X)
    (R : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ Y)
    (T : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ D)
    (hL : ‖L.adjoint ∘L L - 1‖ ≤ 1/4) (hR : ‖R.adjoint ∘L R - 1‖ ≤ 1/4) :
    ‖T‖ ≤ 4 * ‖L ∘L T ∘L R.adjoint‖ := by
  obtain ⟨A,ha,ha',_⟩ := near_isometry_inverse L hL (by norm_num)
  obtain ⟨B,_,_,_,hb,hb'⟩ := near_isometry_inverse R hR (by norm_num)
  let F := L ∘L T ∘L R.adjoint
  have he : T = A ∘L F ∘L B.adjoint := by
    apply ContinuousLinearMap.ext
    intro x
    change T x = (A ∘L L) (T ((R.adjoint ∘L B.adjoint) x))
    rw [ha,hb]
    rfl
  have h₁ : ‖F ∘L B.adjoint‖ ≤ ‖F‖*2 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hb' (norm_nonneg _))
  calc
    ‖T‖ = ‖A ∘L F ∘L B.adjoint‖ := congrArg norm he
    _ ≤ 2*(‖F‖*2) := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ha' h₁ (norm_nonneg _) (by norm_num))
    _ = 4*‖F‖ := by ring

def resolutionChange
    (U : EuclideanSpace ℂ C →L[ℂ] EuclideanSpace ℂ D)
    (B : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ D)
    (b : EuclideanSpace ℂ C →L[ℂ] EuclideanSpace ℂ C) :=
  B - U ∘L b ∘L U.adjoint

theorem resolutionChange_synthesis
    (U : EuclideanSpace ℂ C →L[ℂ] EuclideanSpace ℂ D)
    (B : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ D)
    (b : EuclideanSpace ℂ C →L[ℂ] EuclideanSpace ℂ C)
    (L : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ X)
    (R : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ Y)
    {l : EuclideanSpace ℂ C →L[ℂ] EuclideanSpace ℂ X}
    {r : EuclideanSpace ℂ C →L[ℂ] EuclideanSpace ℂ Y}
    (hL : L ∘L U = l) (hR : R ∘L U = r) :
    L ∘L resolutionChange U B b ∘L R.adjoint =
      L ∘L B ∘L R.adjoint - l ∘L b ∘L r.adjoint := by
  rw [← hL,← hR,ContinuousLinearMap.adjoint_comp]
  apply ContinuousLinearMap.ext
  intro v
  simp [resolutionChange]

theorem resolutionChange_constant {k : ℕ} {p : D → C} (e : I ↪ J)
    (hc : ∀ c, (synthesisFiber p c).card = k)
    {B : EuclideanSpace ℂ (D × J) →L[ℂ] EuclideanSpace ℂ (D × J)}
    {b : EuclideanSpace ℂ (C × I) →L[ℂ] EuclideanSpace ℂ (C × I)}
    (hB : ∀ v, B (constantCells D v) = 0 ∧ B.adjoint (constantCells D v) = 0)
    (hb : ∀ v, b (constantCells C v) = 0 ∧ b.adjoint (constantCells C v) = 0)
    (u : EuclideanSpace ℂ J) :
    let Δ := resolutionChange (cellCopy p e k) B b
    Δ (constantCells D u) = 0 ∧ Δ.adjoint (constantCells D u) = 0 := by
  obtain ⟨v,hv⟩ := cellCopy_constant p e k hc u
  simp only [resolutionChange,map_sub,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,sub_apply,ContinuousLinearMap.comp_apply,hv,
    (hB u).1,(hB u).2,(hb v).1,(hb v).2,map_zero,sub_zero,and_self]

theorem resolutionChange_error {Q q : ℕ} (hq : 0 < q) (hQ : Q = 2*q) (K δ : ℝ) :
    4 * (K * (Q:ℝ)^(-δ) + K * (q:ℝ)^(-δ)) =
      (4*K*(1+(2:ℝ)^δ)) * (Q:ℝ)^(-δ) := by
  have hs : (q:ℝ)^(-δ) = (2:ℝ)^δ * (Q:ℝ)^(-δ) := by
    rw [hQ,Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity),
      ← mul_assoc,← Real.rpow_add (by norm_num),add_neg_cancel,Real.rpow_zero,one_mul]
  rw [hs]
  ring

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

theorem chart_gram {X D ι : Type*} [Fintype X] [Fintype D] [Fintype ι]
    (e : IntegralRowChart ι) (Q N : ℕ) (a : X → D) (z : X → ι → ℤ) :
    let L := incidenceSynthesis Q N a z
    let R := incidenceSynthesis Q N a (e.integer ∘ z)
    ‖R.adjoint ∘L R - 1‖ ≤ ‖L.adjoint ∘L L - 1‖ := by
  intro L R
  let U := e.onCells D Q
  have h : R = L ∘L U := e.synthesis_chart Q N a z
  have he : R.adjoint ∘L R - 1 = e.transport e (L.adjoint ∘L L - 1) := by
    rw [h,ContinuousLinearMap.adjoint_comp]
    apply ContinuousLinearMap.ext
    intro v
    have hu : U.adjoint (U v) = v := by
      rw [← ContinuousLinearMap.comp_apply]
      exact DFunLike.congr_fun (e.onCells_unitary D Q).1 v
    simp only [IntegralRowChart.transport,sub_apply,ContinuousLinearMap.comp_apply,
      one_apply_eq_self,map_sub]
    rw [show (e.onCells D Q).adjoint (e.onCells D Q v) = v from hu]
  rw [he]
  exact e.transport_bound _ _

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {B t q Q j J n N : ℕ} {W V : Finset M.IncidenceRow}
local instance stepIndexFintype : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

/-- The embedding fixes the retained characters and sends each
normalized coarse coefficient to all of its children. -/
structure TensorStep (B q Q j J n N : ℕ) (g : M.Point ℤ)
    (a : W → M.CellIndex J) (b : V → M.CellIndex J)
    (a' : W → M.CellIndex j) (b' : V → M.CellIndex j)
    (U : M.IncidenceCoefficients q j →L[ℂ] M.IncidenceCoefficients Q J)
    (E : ℝ) : Prop where
  isometry : ∀ v, ‖U v‖ = ‖v‖
  left : M.physicalSynthesis true g Q N a ∘L U = M.physicalSynthesis true g q n a'
  right : M.physicalSynthesis false g Q N b ∘L U = M.physicalSynthesis false g q n b'
  bound : ‖resolutionChange U (M.physicalModel g B Q J) (M.physicalModel g B q j)‖ ≤ E
  cancels : ∀ u : EuclideanSpace ℂ (M.IncidenceLabel Q),
    let Δ := resolutionChange U (M.physicalModel g B Q J) (M.physicalModel g B q j)
    Δ (constantCells _ u) = 0 ∧ Δ.adjoint (constantCells _ u) = 0

theorem TensorStep.synthesis
    {a : W → M.CellIndex J} {b : V → M.CellIndex J}
    {a' : W → M.CellIndex j} {b' : V → M.CellIndex j}
    {U : M.IncidenceCoefficients q j →L[ℂ] M.IncidenceCoefficients Q J}
    {E : ℝ} {g : M.Point ℤ}
    (h : M.TensorStep B q Q j J n N g a b a' b' U E) :
    M.physicalSynthesis true g Q N a ∘L
      resolutionChange U (M.physicalModel g B Q J) (M.physicalModel g B q j) ∘L
      (M.physicalSynthesis false g Q N b).adjoint =
      M.localModel B Q N a b - M.localModel B q n a' b' := by
  rw [resolutionChange_synthesis _ _ _ _ _ h.left h.right,
    M.physicalSynthesis_model,M.physicalSynthesis_model]

theorem tensor_diff (g : M.Point ℤ) (hB : M.IsIncidenceRadius B)
    (hq : 0 < q) (hQ : Q = 2*q) (hj : 0 < j) (hJ : 0 < J) (hd : j ∣ J)
    {σ : M.Vertical (R := ℝ)} {U G K δ : ℝ}
    {a : W → M.CellIndex J} {b : V → M.CellIndex J}
    {a' : W → M.CellIndex j} {b' : V → M.CellIndex j}
    (h : M.TensorWindow B t N U G σ a b) (h' : M.TensorWindow B t n U G σ a' b')
    (hA : M.TensorAccuracy B Q t N σ a b (K*(Q:ℝ)^(-δ)))
    (hA' : M.TensorAccuracy B q t n σ a' b' (K*(q:ℝ)^(-δ))) :
    ∃ L, M.TensorStep B q Q j J n N g a b a' b' L ((4*K*(1+(2:ℝ)^δ))*(Q:ℝ)^(-δ)) := by
  obtain ⟨p,hp⟩ := M.cellParent hB.1 hj hJ hd
  have parent {x : M.RealIncidenceRow} {i : M.CellIndex J} {l : M.CellIndex j}
      (hx : x ∈ M.incidenceCell B J i) (hy : x ∈ M.incidenceCell B j l) : p i = l :=
    (M.incidenceCell_unique hB.1 hj (M.incidenceCell_subset hB.1 i hx)).unique (hp i hx) hy
  have ha (x) : p (a x) = a' x := parent (h.leftCell x) (h'.leftCell x)
  have hb (y) : p (b y) = b' y := parent (h.rightCell y) (h'.rightCell y)
  let i₀ : M.CellIndex j := (⟨0,hj⟩,fun _ => ⟨0,hj⟩)
  let k := (synthesisFiber p i₀).card
  have hcount (i) := child_count ha h'.leftCount h.leftCount i
  have hn : k * N = n := hcount i₀
  have hk : 0 < k := by
    by_contra! he
    have h₀ := h'.nonempty
    simp [Nat.eq_zero_of_le_zero he] at hn
    omega
  have hc (i) : (synthesisFiber p i).card = k :=
    Nat.eq_of_mul_eq_mul_right h.nonempty ((hcount i).trans hn.symm)
  let e := retainedInclusion (Option M.verticalIndices) (show q ≤ Q by omega)
  let L := cellCopy p e k
  have hx : M.physicalSynthesis true g Q N a ∘L L = M.physicalSynthesis true g q n a' :=
    cellCopy_synthesis (show q ≤ Q by omega) hn p a' a ha ((M.physicalChart true g).integer ∘ M.localRow W)
  have hy : M.physicalSynthesis false g Q N b ∘L L = M.physicalSynthesis false g q n b' :=
    cellCopy_synthesis (show q ≤ Q by omega) hn p b' b hb ((M.physicalChart false g).integer ∘ M.localRow V)
  refine ⟨L,cellCopy_isometry p e k hk hc,hx,hy,?_,
    resolutionChange_constant e hc (M.physicalModel_constant g hB hJ)
      (M.physicalModel_constant g hB hj)⟩
  refine (tensor_remove_synthesis (M.physicalSynthesis true g Q N a)
    (M.physicalSynthesis false g Q N b) _
    ((chart_gram (M.physicalChart true g) Q N a (M.localRow W)).trans hA.leftGram)
    ((chart_gram (M.physicalChart false g) Q N b (M.localRow V)).trans hA.rightGram)).trans ?_
  rw [resolutionChange_synthesis _ _ _ _ _ hx hy,M.physicalSynthesis_model,
    M.physicalSynthesis_model,← resolutionChange_error hq hQ]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (M.weightedWindow t (M.normalizedRightShift t σ) W V) _).trans ?_
  exact add_le_add ((norm_sub_rev _ _).trans_le hA.error) hA'.error

end GradedModel

end NilpotentActions
end
