module

public import Nilpotent.Quartic.LagDifferences

/-!
# Nearby rows
-/

@[expose] public section

noncomputable section
namespace NilpotentActions.GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def sliceLeft (c : ℤ) (h : M.Slice (0:ℤ)) : M.Slice c ≃ M.Slice c where
  toFun r := ⟨h.val*r.val,by simp [M.horizontalSum_mul,h.property,r.property]⟩
  invFun r := ⟨h.val⁻¹*r.val,by simp [M.horizontalSum_mul,M.horizontalSum_inv,h.property,r.property]⟩
  left_inv r := Subtype.ext (inv_mul_cancel_left h.val r.val)
  right_inv r := Subtype.ext (mul_inv_cancel_left h.val r.val)

/-- The counting bijection from the first row space to the second. -/
def rowIdentification (c : ℤ) (h : M.Slice (0:ℤ)) : M.IncidenceRow ≃ M.IncidenceRow :=
  ((M.sliceYX c).trans (M.sliceLeft c h)).trans (M.sliceXY c).symm

theorem rowIdentification_apply (c : ℤ) (h : M.Slice (0:ℤ)) (r : M.IncidenceRow) :
    (M.sliceXY c (M.rowIdentification c h r)).val = h.val * (M.sliceYX c r).val := by
  unfold rowIdentification
  rw [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem rowIdentification_count (c : ℤ) (h : M.Slice (0:ℤ)) (f : M.IncidenceRow → ℝ) :
    (∑' r, f (M.rowIdentification c h r)) = ∑' s, f s :=
  (M.rowIdentification c h).tsum_eq f

/-- A shift at endpoint `b`, expressed in the two charts at endpoint `c`. -/
def rowMultiplier (c b : ℤ) (h : M.Slice (0:ℤ)) :=
  M.xAxis (b-c) * h.val * M.yAxis (c-b)

theorem rowIdentification_change [M.AxisLaws] (c b : ℤ) (h : M.Slice (0:ℤ))
    (r : M.IncidenceRow) :
    (M.sliceXY c (M.rowIdentification b h r)).val =
      M.rowMultiplier c b h * (M.sliceYX c r).val := by
  have hq (s : M.IncidenceRow) :
      (M.sliceXY c s).val = M.xAxis (b-c) * (M.sliceXY b s).val := by
    rcases s with ⟨y,u⟩
    rw [M.sliceXY_left_shift (-y-b) y c u,show -(-y-b+y+c) = b-c by ring]
    rfl
  have hp (s : M.IncidenceRow) :
      (M.sliceYX b s).val = M.yAxis (c-b) * (M.sliceYX c s).val := by
    rcases s with ⟨x,u⟩
    rw [M.sliceYX_left_shift x (-x-c) b u,show -(x+(-x-c)+b) = c-b by ring]
    rfl
  rw [hq,M.rowIdentification_apply,hp,rowMultiplier]
  group

def rowMultiplierRadius (C : ℝ) := M.gaugeConstant * (M.gaugeConstant*(1+C) + 1)

theorem rowMultiplier_bound {c b : ℤ} {h : M.Slice (0:ℤ)} {t C : ℝ}
    (hb : |(b:ℝ)-c| ≤ t) (hh : M.latticeGauge h.val ≤ C*t) :
    M.latticeGauge (M.rowMultiplier c b h) ≤ M.rowMultiplierRadius C * t := by
  have hG := zero_le_one.trans M.one_le_gaugeConstant
  have hx : M.latticeGauge (M.xAxis (b-c)) ≤ t := by
    rw [M.latticeGauge_coordinateAxis _ M.xWeight,Int.cast_sub]
    exact hb
  have hy : M.latticeGauge (M.yAxis (c-b)) ≤ t := by
    rw [M.latticeGauge_coordinateAxis _ M.yWeight,Int.cast_sub,abs_sub_comm]
    exact hb
  have h1 := (M.latticeGauge_mul _ _).trans (mul_le_mul_of_nonneg_left (add_le_add hx hh) hG)
  refine (M.latticeGauge_mul _ _).trans
    ((mul_le_mul_of_nonneg_left (add_le_add h1 hy) hG).trans_eq ?_)
  unfold rowMultiplierRadius
  ring

def rowDistortion (C : ℝ) :=
  M.gaugeConstant * (M.rowMultiplierRadius C + M.gaugeConstant*(1 + M.rowMultiplierRadius C))

theorem one_le_rowDistortion {C : ℝ} (hC : 0 ≤ C) : 1 ≤ M.rowDistortion C := by
  have hG := M.one_le_gaugeConstant
  have hb : 0 ≤ M.rowMultiplierRadius C := by unfold rowMultiplierRadius; positivity
  exact one_le_mul_of_one_le_of_one_le hG ((one_le_mul_of_one_le_of_one_le hG
    (le_add_of_nonneg_right hb)).trans (le_add_of_nonneg_left hb))

theorem rowDistance_transfer {C t R : ℝ} {p q x y : M.Point ℝ}
    (hR : 1 ≤ R) (hp : M.gaugeDist x p ≤ M.rowMultiplierRadius C * t)
    (hq : M.gaugeDist y q ≤ M.rowMultiplierRadius C * t)
    (hd : M.gaugeDist p q ≤ R*t) :
    M.gaugeDist x y ≤ M.rowDistortion C * R * t := by
  have hG := zero_le_one.trans M.one_le_gaugeConstant
  have h := le_mul_of_one_le_left ((M.gauge_nonneg _).trans hp) hR
  rw [M.gaugeDist_symm] at hq
  have h₁ := (M.gaugeDist_triangle p q y).trans
    (mul_le_mul_of_nonneg_left (add_le_add hd (hq.trans h)) hG)
  refine (M.gaugeDist_triangle x p y).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (hp.trans h) h₁) hG).trans_eq ?_)
  unfold rowDistortion
  ring

variable [M.AxisLaws]

theorem rowIdentification_displacement {c b : ℤ} {h : M.Slice (0:ℤ)} {t C : ℝ}
    (hb : |(b:ℝ)-c| ≤ t) (hh : M.latticeGauge h.val ≤ C*t) (r : M.IncidenceRow) :
    M.gaugeDist (M.matrixPoint .S (M.rowIdentification b h r,c)) (M.matrixPoint .P (r,c)) ≤
      M.rowMultiplierRadius C * t := by
  change M.gaugeDist (M.latticeReal (M.sliceXY c (M.rowIdentification b h r)).val)
    (M.latticeReal (M.sliceYX c r).val) ≤ _
  rw [M.gaugeDist_latticeReal,M.rowIdentification_change,mul_inv_cancel_right]
  exact M.rowMultiplier_bound hb hh

theorem rowIdentification_distance {c b : ℤ} {h : M.Slice (0:ℤ)} {t C : ℝ}
    (hb : |(b:ℝ)-c| ≤ t) (hh : M.latticeGauge h.val ≤ C*t) (r s : M.IncidenceRow)
    {R : ℝ} (hR : 1 ≤ R) :
    let e := M.rowIdentification b h
    (M.observationDistance .P c r s ≤ R*t →
      M.observationDistance .S c (e r) (e s) ≤ M.rowDistortion C * R * t) ∧
    (M.observationDistance .S c r s ≤ R*t →
      M.observationDistance .P c (e.symm r) (e.symm s) ≤ M.rowDistortion C * R * t) := by
  intro e
  have hu := M.rowIdentification_displacement hb hh
  have hv (x) : M.gaugeDist (M.matrixPoint .P (e.symm x,c)) (M.matrixPoint .S (x,c)) ≤
      M.rowMultiplierRadius C * t := by
    rw [M.gaugeDist_symm]
    have hx := hu (e.symm x)
    change M.gaugeDist (M.matrixPoint .S (e (e.symm x),c)) _ ≤ _ at hx
    rw [Equiv.apply_symm_apply] at hx
    exact hx
  exact ⟨M.rowDistance_transfer hR (hu r) (hu s),M.rowDistance_transfer hR (hv r) (hv s)⟩

end NilpotentActions.GradedModel
end

noncomputable section
namespace NilpotentActions

/-- A nonnegative pair measure whose two marginals are bounded by
`B` times counting measure. -/
structure PairMarginals {R : Type*} (p : R × R → ℝ) (B : ℝ) : Prop where
  nonneg : 0 ≤ p
  left : ∀ r, Summable (fun s => p (r,s)) ∧ (∑' s, p (r,s)) ≤ B
  right : ∀ r, Summable (fun s => p (s,r)) ∧ (∑' s, p (s,r)) ≤ B

namespace PairMarginals
variable {R : Type*} {p : R × R → ℝ} {B : ℝ}

theorem swap (hp : PairMarginals p B) :
    PairMarginals (fun z => p (z.2,z.1)) B :=
  ⟨fun z => hp.nonneg (z.2, z.1), hp.right, hp.left⟩

theorem of_le (hp : PairMarginals p B) {p' : R × R → ℝ} (hn : 0 ≤ p') {A : ℝ}
    (ha : 0 ≤ A) (h : ∀ z, p' z ≤ A * p z) : PairMarginals p' (A*B) := by
  have hb {f g : R → ℝ} (hg : Summable g ∧ (∑' i, g i) ≤ B)
      (hf : ∀ i, 0 ≤ f i) (hl : ∀ i, f i ≤ A * g i) :
      Summable f ∧ (∑' i, f i) ≤ A*B := by
    have hs := (hg.1.mul_left A).of_nonneg_of_le hf hl
    refine ⟨hs,(hs.tsum_le_tsum hl (hg.1.mul_left A)).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hg.2 ha
  exact ⟨hn,fun r => hb (hp.left r) (fun i => hn _) (fun i => h _),
    fun r => hb (hp.right r) (fun i => hn _) (fun i => h _)⟩

set_option maxHeartbeats 800000 in
theorem energy_left (hp : PairMarginals p B) (e : R ≃ R) {f : R → ℝ}
    (hf : 0 ≤ f) (hs : Summable f) :
    Summable (fun z : R × R => p z * f (e z.1)) ∧
    (∑' z : R × R, p z * f (e z.1)) ≤ B * ∑' r, f r := by
  have he : Summable (fun r => f (e r)) := (e.summable_iff (f := f)).mpr hs
  have hu := sumCost_product (f := fun z : R × R => p z * f (e z.1))
    (fun z => mul_nonneg (hp.nonneg z) (hf _)) (he.mul_left B) (by
      intro r
      obtain ⟨hr,ht⟩ := hp.left r
      refine ⟨hr.mul_right (f (e r)),?_⟩
      dsimp only
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right ht (hf _))
  rw [tsum_mul_left,e.tsum_eq f] at hu
  exact hu

theorem energy (hp : PairMarginals p B) (e : R ≃ R) {f : R → ℝ}
    (hf : 0 ≤ f) (hs : Summable f) :
    Summable (fun z : R × R => p z * (f (e z.2) + f (e z.1))) ∧
    (∑' z : R × R, p z * (f (e z.2) + f (e z.1))) ≤ 2*B * ∑' r, f r := by
  obtain ⟨hl,hl'⟩ := hp.energy_left e hf hs
  obtain ⟨hr,hr'⟩ := hp.swap.energy_left e hf hs
  let g := fun z : R × R => p z * f (e z.2)
  have hg : Summable g := (Equiv.prodComm R R).summable_iff.mp hr
  have hu : (∑' z, g z) ≤ B * ∑' r, f r :=
    ((Equiv.prodComm R R).tsum_eq g).symm.trans_le hr'
  simp only [mul_add]
  refine ⟨hg.add hl,?_⟩
  rw [hg.tsum_add hl,mul_assoc,two_mul]
  exact add_le_add hu hl'

end PairMarginals
end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions.RowObservation
variable {R : Type*} (P : ℕ → RowObservation R) (k : ℕ)

/-- The law of two conditionally independent rows drawn using the same history. -/
def posteriorPair (z : R × R) :=
  ∑' m, historyWeight P (k+1) z.1 m * posterior P m z.2

theorem posteriorPair_formula (r s : R) :
    posteriorPair P k (r,s) = ∑' m : Fin (k+1) → R,
      historyMass P m * posterior P m r * posterior P m s := by
  refine tsum_congr fun m => ?_
  rw [show historyMass P m * posterior P m r = historyWeight P (k+1) r m from
    mul_div_cancel₀ _ (historyMass_pos P m).ne']

theorem posteriorPair_nonneg : 0 ≤ posteriorPair P k :=
  fun _ => tsum_nonneg (fun _ => mul_nonneg (historyWeight_pos P _ _ _).le (posterior_pos P _ _).le)

theorem posteriorPair_symm (r s : R) : posteriorPair P k (r,s) = posteriorPair P k (s,r) := by
  rw [posteriorPair_formula,posteriorPair_formula]
  exact tsum_congr fun _ => by ring

theorem posteriorPair_left (r : R) : HasSum (fun s => posteriorPair P k (r,s)) 1 := by
  let f := fun z : (Fin (k+1) → R) × R => historyWeight P (k+1) r z.1 * posterior P z.1 z.2
  have hpos : 0 ≤ f := fun _ => mul_nonneg (historyWeight_pos P _ _ _).le (posterior_pos P _ _).le
  have hm (m) : HasSum (fun s => f (m,s)) (historyWeight P (k+1) r m) := by
    simpa only [mul_one] using (posterior_hasSum P m).mul_left (historyWeight P (k+1) r m)
  have hs := (sumCost_product hpos (historyWeight_labels P (k+1) r).summable
    (fun m => ⟨(hm m).summable,(hm m).tsum_eq.le⟩)).1
  have hg : Summable (fun s => posteriorPair P k (r,s)) := hs.prod_symm.prod
  refine hg.hasSum_iff.mpr (hs.prod_symm.tsum_prod.symm.trans
    (((Equiv.prodComm _ _).tsum_eq f).trans ?_))
  rw [hs.tsum_prod]
  exact (tsum_congr fun m => (hm m).tsum_eq).trans (historyWeight_labels P (k+1) r).tsum_eq

theorem posteriorPair_right (s : R) : HasSum (fun r => posteriorPair P k (r,s)) 1 := by
  simp_rw [posteriorPair_symm P k _ s]
  exact posteriorPair_left P k s

theorem posteriorPair_marginals : PairMarginals (posteriorPair P k) 1 :=
  ⟨posteriorPair_nonneg P k,
   fun r => ⟨(posteriorPair_left P k r).summable,(posteriorPair_left P k r).tsum_eq.le⟩,
   fun r => ⟨(posteriorPair_right P k r).summable,(posteriorPair_right P k r).tsum_eq.le⟩⟩

/-- For fixed physical row, a function of the last label integrates
against the density at the last observation. -/
theorem historyWeight_last (r : R) {a : R → ℝ} (ha : 0 ≤ a)
    (hs : Summable (fun l => (P k).density r l * a l)) :
    HasSum (fun m => historyWeight P (k+1) r m * a (m (Fin.last k)))
      (∑' l, (P k).density r l * a l) := by
  let e := Fin.snocEquiv (fun _ : Fin (k+1) => R)
  apply e.hasSum_iff.mp
  have ht := historyWeight_labels P k r
  have hm := hs.hasSum.mul ht (hs.mul_of_nonneg ht.summable
    (fun l => mul_nonneg ((P k).pos _ _).le (ha l))
    (fun y => (historyWeight_pos P k r y).le))
  have he : (fun m => historyWeight P (k+1) r m * a (m (Fin.last k))) ∘ e =
      fun z => ((P k).density r z.1 * a z.1) * historyWeight P k r z.2 := by
    funext z
    change historyWeight P (k+1) r (Fin.snoc z.2 z.1) *
      a ((Fin.snoc z.2 z.1 : Fin (k+1) → R) (Fin.last k)) = _
    rw [historyWeight_snoc,Fin.snoc_last]
    ring
  rw [he]
  simpa only [mul_one] using hm

set_option maxHeartbeats 800000 in
/-- Exponential moments compose through the last observation. -/
theorem posteriorPair_moment {f a : R → ℝ} (r : R) (hf : 0 ≤ f) (ha : 0 ≤ a)
    {C : ℝ} (hC : 0 < C)
    (hs : Summable (fun l => (P k).density r l * a l) ∧
      (∑' l, (P k).density r l * a l) ≤ C)
    (hb : ∀ m : Fin (k+1) → R, Summable (fun s => posterior P m s * f s) ∧
      (∑' s, posterior P m s * f s) ≤ a (m (Fin.last k)) * C) :
    Summable (fun s => posteriorPair P k (r,s) * f s) ∧
    (∑' s, posteriorPair P k (r,s) * f s) ≤ C^2 := by
  let g := fun z : (Fin (k+1) → R) × R => historyWeight P (k+1) r z.1 *
    (posterior P z.1 z.2 * f z.2)
  have hn : 0 ≤ g := fun z => mul_nonneg (historyWeight_pos P _ _ _).le
    (mul_nonneg (posterior_pos P _ _).le (hf _))
  have ht := (historyWeight_last P k r ha hs.1).mul_right C
  obtain ⟨hg,hu⟩ := sumCost_product hn ht.summable (by
    intro m
    refine ⟨(hb m).1.mul_left (historyWeight P (k+1) r m),?_⟩
    dsimp only [g]
    rw [tsum_mul_left,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb m).2 (historyWeight_pos P _ _ _).le)
  have he : (fun s => posteriorPair P k (r,s) * f s) = fun s => ∑' m, g (m,s) := by
    funext s
    simp only [posteriorPair,g,← tsum_mul_right,mul_assoc]
  rw [he]
  refine ⟨hg.prod_symm.prod,hg.prod_symm.tsum_prod.symm.trans_le
    (((Equiv.prodComm _ _).tsum_eq g).trans_le (hu.trans ?_))⟩
  rw [ht.tsum_eq,sq]
  exact mul_le_mul_of_nonneg_right hs.2 hC.le

end NilpotentActions.RowObservation
end

noncomputable section
namespace NilpotentActions
open RowObservation

theorem RowObservation.posterior_single {R : Type*} (P : ℕ → RowObservation R) (l r : R) :
    posterior P (fun _ : Fin 1 => l) r = (P 0).density r l := by
  have he (s : R) : historyWeight P 1 s (fun _ => l) = (P 0).density s l := by
    simp [historyWeight]
  simp only [posterior,historyMass,he,((P 0).rows l).tsum_eq,div_one]

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- Posterior localization gives the last label's density at a fixed row. In a history
of length one the normalizing mass equals one by the counting marginal. -/
theorem pairDensity [M.AxisLaws] :
    ∃ L₀ B : ℝ, 2 ≤ L₀ ∧ 0 < B ∧
    ∀ (side : ProductTileSide) (c : ℕ → ℤ) {t : ℕ → ℝ} (ht : ∀ j, 1 ≤ t j)
      {L : ℝ}, L₀ ≤ L → ∀ k, ObservationAncestors c t L k →
    let P := M.observationSequence side c ht
    let D := M.observationDistance side (c k)
    (∀ r l, t k ^ M.rowDimension * (P k).density r l ≤ B * Real.exp (-(1/2:ℝ)*(D l r / t k))) ∧
    (∀ (m : Fin (k+1) → M.IncidenceRow) s, t k ^ M.rowDimension * posterior P m s ≤
      B * Real.exp (-(1/2:ℝ)*(D s (m (Fin.last k)) / t k))) := by
  obtain ⟨L₀,B,hL₀,hB,h⟩ := M.posteriorLocal
  obtain ⟨_,_,hb⟩ := h 0
  refine ⟨L₀,B,hL₀,hB,?_⟩
  intro side c t ht L hl k hk P D
  refine ⟨?_,fun m s => (hb side c ht hl k hk m s).1⟩
  intro r l
  let a : ℕ → ℤ := fun _ => c k
  let u : ℕ → ℝ := fun _ => t k
  have h0 : ObservationAncestors a u L 0 := by
    constructor
    · intro j _
      simp only [a,sub_self,abs_zero,u]
      exact zero_le_one.trans (ht k)
    · intro j _
      simp only [u,Nat.zero_sub,pow_zero,one_mul,le_refl]
  have hu : ∀ j, 1 ≤ u j := fun _ => ht k
  have hh := (hb side a hu hl 0 h0 (fun _ => l) r).1
  rw [posterior_single] at hh
  unfold D
  rw [M.observationDistance_symm]
  exact hh

/-- Integrating a quarter of the exponential distance against either
density leaves enough decay for the fiber volume bound. -/
theorem observationMoment {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (side : ProductTileSide) (c : ℤ) {t : ℝ}, 1 ≤ t →
      ∀ l (p : M.IncidenceRow → ℝ), 0 ≤ p →
      (∀ s, t^M.rowDimension*p s ≤ B * Real.exp (-(1/2:ℝ)*(M.observationDistance side c s l/t))) →
      let g := fun s => p s * Real.exp ((1/4:ℝ)*(M.observationDistance side c s l/t))
      Summable g ∧ (∑' s, g s) ≤ C := by
  obtain ⟨A,hA,h⟩ := M.observationExponentialSum (by norm_num : (0:ℝ) < 1/4)
  refine ⟨B*A,by positivity,?_⟩
  intro side c t ht l p hp hd g
  have hv : 0 < t^M.rowDimension := by positivity
  let w := fun s => Real.exp (-(1/4:ℝ)*(M.observationDistance side c s l/t))
  obtain ⟨hs,hu⟩ := h side c ht l
  have hbound (s) : g s ≤ B / t^M.rowDimension * w s := by
    apply (mul_le_mul_iff_right₀ hv).mp
    dsimp only [g,w]
    rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hv.ne']
    refine (mul_le_mul_of_nonneg_right (hd s) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hm := (hs.mul_left (B / t^M.rowDimension)).of_nonneg_of_le
    (fun s => mul_nonneg (hp s) (Real.exp_pos _).le) hbound
  refine ⟨hm,(hm.tsum_le_tsum hbound (hs.mul_left _)).trans ?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ B / t^M.rowDimension)).trans_eq ?_
  field_simp

theorem observationMoment_triangle (side : ProductTileSide) (c : ℤ) {t : ℝ} (ht : 0 < t)
    (r s l : M.IncidenceRow) :
    Real.exp ((4*M.gaugeConstant)⁻¹ * (M.observationDistance side c r s/t)) ≤
      Real.exp ((1/4:ℝ)*(M.observationDistance side c l r / t)) *
      Real.exp ((1/4:ℝ)*(M.observationDistance side c s l / t)) := by
  have hG := zero_lt_one.trans_le M.one_le_gaugeConstant
  rw [← Real.exp_add,Real.exp_le_exp,M.observationDistance_symm side c l r,
    M.observationDistance_symm side c s l]
  have h : M.observationDistance side c r s ≤ M.gaugeConstant *
      (M.observationDistance side c r l + M.observationDistance side c l s) :=
    M.gaugeDist_triangle _ _ _
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h ht.le)
    (by positivity : 0 ≤ (4*M.gaugeConstant)⁻¹)).trans_eq ?_
  field_simp

end GradedModel
end NilpotentActions
end

noncomputable section
open scoped Classical
namespace NilpotentActions

namespace PairMarginals
variable {R : Type*} {p D : R × R → ℝ} {a B : ℝ}

theorem exp_tail (hp : 0 ≤ p) (ha : 0 < a)
    (h : PairMarginals (fun z => p z * Real.exp (a * D z)) B) (x : ℝ) :
    PairMarginals (fun z => if x < D z then p z else 0) (B * Real.exp (-a*x)) := by
  rw [mul_comm B]
  refine h.of_le (fun z => by split; exact hp z; exact le_rfl) (Real.exp_pos _).le ?_
  intro z
  split
  next hx =>
    rw [mul_left_comm,← Real.exp_add]
    exact le_mul_of_one_le_right (hp z) (Real.one_le_exp (by nlinarith [mul_lt_mul_of_pos_left hx ha]))
  next => exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hp z) (Real.exp_pos _).le)

theorem exp_secondMoment (hp : 0 ≤ p) (ha : 0 < a) (hD : 0 ≤ D)
    (h : PairMarginals (fun z => p z * Real.exp (a * D z)) B) :
    PairMarginals (fun z => p z * (max 1 (D z))^2) ((1+(2/a)^2) * B) := by
  refine h.of_le (fun z => mul_nonneg (hp z) (sq_nonneg _)) (by positivity) ?_
  intro z
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hp z)
  by_cases hx : D z ≤ 1
  · rw [max_eq_left hx,one_pow]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (sq_nonneg _))
      (Real.one_le_exp (mul_nonneg ha.le (hD z)))
  rw [max_eq_right (le_of_not_ge hx)]
  have hu : D z ≤ 2/a * Real.exp (a * D z / 2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith only [Real.add_one_le_exp (a * D z / 2)]
  refine (pow_le_pow_left₀ (hD z) hu 2).trans ?_
  rw [mul_pow,sq (Real.exp _),← Real.exp_add,add_halves]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le

end PairMarginals

namespace GradedModel
open RowObservation
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- The common history law has a uniform exponential moment in the
distance divided by the last scale, at both fixed rows. -/
theorem posteriorPairExponential :
    ∃ L₀ B a : ℝ, 2 ≤ L₀ ∧ 0 < B ∧ 0 < a ∧
    ∀ (side : ProductTileSide) (c : ℕ → ℤ) {t : ℕ → ℝ} (ht : ∀ j, 1 ≤ t j)
      {L : ℝ}, L₀ ≤ L → ∀ k, ObservationAncestors c t L k →
    let P := M.observationSequence side c ht
    PairMarginals (fun z => posteriorPair P k z *
      Real.exp (a*(M.observationDistance side (c k) z.1 z.2/t k))) B := by
  obtain ⟨L₀,H,hL₀,hH,hd⟩ := M.pairDensity
  obtain ⟨C,hC,h⟩ := M.observationMoment hH
  have hG := zero_lt_one.trans_le M.one_le_gaugeConstant
  let a := (4*M.gaugeConstant)⁻¹
  refine ⟨L₀,C^2,a,hL₀,by positivity,by unfold a; positivity,?_⟩
  intro side c t ht L hL k hk P
  let D := M.observationDistance side (c k)
  let w := fun s l => Real.exp ((1/4:ℝ) * (D s l / t k))
  let g := fun z : M.IncidenceRow × M.IncidenceRow =>
    posteriorPair P k z * Real.exp (a * (D z.1 z.2 / t k))
  obtain ⟨h₁,h₂⟩ := hd side c ht hL k hk
  have hleft (r) : Summable (fun s => g (r,s)) ∧ (∑' s, g (r,s)) ≤ C^2 := by
    have hs := h side (c k) (ht k) r ((P k).density r) (fun l => ((P k).pos r l).le) (h₁ r)
    refine posteriorPair_moment P k (f := fun s => Real.exp (a*(D r s / t k)))
      (a := fun l => w l r) r (fun _ => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le) hC hs ?_
    intro m
    let l := m (Fin.last k)
    obtain ⟨hs',hu⟩ := h side (c k) (ht k) l (posterior P m)
      (fun s => (posterior_pos P m s).le) (h₂ m)
    have hb (s) : posterior P m s * Real.exp (a * (D r s/t k)) ≤
        w l r * (posterior P m s * w s l) := by
      rw [mul_left_comm (w l r)]
      exact mul_le_mul_of_nonneg_left
        (M.observationMoment_triangle side (c k) (zero_lt_one.trans_le (ht k)) r s l)
        (posterior_pos P m s).le
    have hf := (hs'.mul_left (w l r)).of_nonneg_of_le (fun s => mul_nonneg
      (posterior_pos P m s).le (Real.exp_pos _).le) hb
    refine ⟨hf,(hf.tsum_le_tsum hb (hs'.mul_left (w l r))).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
  refine ⟨fun z => mul_nonneg (posteriorPair_nonneg P k z) (Real.exp_pos _).le,hleft,?_⟩
  intro s
  have he : (fun r => g (r,s)) = fun r => g (s,r) := by
    funext r
    dsimp only [g,D]
    rw [posteriorPair_symm,M.observationDistance_symm]
  change Summable (fun r => g (r,s)) ∧ (∑' r, g (r,s)) ≤ C^2
  rw [he]
  exact hleft s

/-- On the strict tail both marginals decay exponentially. -/
theorem posteriorPairTail :
    ∃ L₀ B a : ℝ, 2 ≤ L₀ ∧ 0 < B ∧ 0 < a ∧
    ∀ (side : ProductTileSide) (c : ℕ → ℤ) {t : ℕ → ℝ} (ht : ∀ j, 1 ≤ t j)
      {L : ℝ}, L₀ ≤ L → ∀ k, ObservationAncestors c t L k → ∀ x : ℝ,
    let P := M.observationSequence side c ht
    PairMarginals (fun z => if x * t k < M.observationDistance side (c k) z.1 z.2
      then posteriorPair P k z else 0) (B * Real.exp (-a*x)) := by
  obtain ⟨L₀,B,a,hL₀,hB,ha,h⟩ := M.posteriorPairExponential
  refine ⟨L₀,B,a,hL₀,hB,ha,?_⟩
  intro side c t ht L hl k hk x P
  have hu := PairMarginals.exp_tail (D := fun z => M.observationDistance side (c k) z.1 z.2 / t k)
    (posteriorPair_nonneg P k) ha (h side c ht hl k hk) x
  simpa only [lt_div_iff₀ (zero_lt_one.trans_le (ht k))] using hu

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.Frobenius
namespace NilpotentActions

variable {Z I : Type*} [Fintype Z]

theorem matrixHSsq_norm_sq (A : Matrix Z Z ℂ) : matrixHSsq A = ‖A‖^2 := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  exact (Real.sq_sqrt (matrixHSsq_nonneg A)).symm

theorem matrixHSsq_sub_le_two (A B : Matrix Z Z ℂ) :
    matrixHSsq (A-B) ≤ 2*(matrixHSsq A + matrixHSsq B) := by
  simp only [matrixHSsq_norm_sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le A B) 2).trans ?_
  nlinarith [sq_nonneg (‖A‖ - ‖B‖)]

theorem matrixHSsq_sum_le (s : Finset I) (A : I → Matrix Z Z ℂ)
    {w : I → ℝ} (hw : ∀ i ∈ s, 0 < w i) :
    matrixHSsq (∑ i ∈ s, A i) ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, matrixHSsq (A i) / w i := by
  simp only [matrixHSsq_norm_sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i hi => (hw i hi).le)
    (fun i hi => div_nonneg (sq_nonneg _) (hw i hi).le) ?_
  intro i hi
  rw [mul_div_cancel₀ _ (hw i hi).ne']

/-- Cauchy–Schwarz for a probability mass and a bounded scalar multiplier. -/
theorem matrixHSsq_labelSum {p b : I → ℝ} (hp : 0 ≤ p) (hs : HasSum p 1)
    {C : ℝ} (_hC : 0 ≤ C) (hb : ∀ i, |b i| ≤ C) {f : I → Matrix Z Z ℂ}
    (hf : Summable (fun i => p i * matrixHSsq (f i))) :
    Summable (fun i => (p i * b i) • f i) ∧
      matrixHSsq (∑' i, (p i * b i) • f i) ≤ C^2 * ∑' i, p i * matrixHSsq (f i) := by
  simp only [matrixHSsq_norm_sq] at hf ⊢
  have ht : Summable (fun i => p i * ‖f i‖) := by
    refine (hs.summable.add hf).of_nonneg_of_le (fun i => mul_nonneg (hp i) (norm_nonneg _)) ?_
    intro i
    rw [show p i + p i * ‖f i‖^2 = p i * (1 + ‖f i‖^2) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖f i‖ - 1)]) (hp i)
  let a := ∑' i, p i * ‖f i‖
  have hpair (i) : (2*a)*(p i * ‖f i‖) ≤ p i * a^2 + p i * ‖f i‖^2 := by
    rw [mul_left_comm,← mul_add]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a - ‖f i‖)]) (hp i)
  have hsum := (ht.mul_left (2*a)).tsum_le_tsum hpair ((hs.summable.mul_right (a^2)).add hf)
  rw [tsum_mul_left,(hs.summable.mul_right (a^2)).tsum_add hf,tsum_mul_right,hs.tsum_eq,
    one_mul] at hsum
  have ha : a^2 ≤ ∑' i, p i * ‖f i‖^2 := by unfold a at *; linarith only [hsum]
  have hu (i) : ‖(p i * b i) • f i‖ ≤ C * (p i * ‖f i‖) := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp i),mul_comm (p i),
      mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb i) (mul_nonneg (hp i) (norm_nonneg _))
  have hm := (ht.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) hu
  refine ⟨hm.of_norm, (pow_le_pow_left₀ (norm_nonneg _) ((norm_tsum_le_tsum_norm hm).trans
    (hm.tsum_le_tsum hu (ht.mul_left C))) 2).trans ?_⟩
  rw [tsum_mul_left,mul_pow]
  exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)

namespace RowObservation
variable {R : Type*} (P : ℕ → RowObservation R) {n N : ℕ}

def rowLabelMean (f : (Fin N → R) → Matrix Z Z ℂ) (r : R) :=
  ∑' y, historyWeight P N r y • f y

def rowLabelEnergy (f : (Fin N → R) → Matrix Z Z ℂ) (r : R) :=
  ∑' y, historyWeight P N r y * matrixHSsq (f y)

theorem rowLabelMean_sq {f : (Fin N → R) → Matrix Z Z ℂ} {r : R}
    (hf : Summable (fun y => historyWeight P N r y * matrixHSsq (f y))) :
    Summable (fun y => historyWeight P N r y • f y) ∧
    matrixHSsq (rowLabelMean P f r) ≤ rowLabelEnergy P f r := by
  have h := matrixHSsq_labelSum (fun i => (historyWeight_pos P N r i).le)
    (historyWeight_labels P N r) (b := fun _ => 1) zero_le_one
    (fun _ => (abs_of_pos zero_lt_one).le) hf
  simp only [mul_one,one_pow,one_mul] at h
  exact h

theorem historyWeight_fiber (h : n ≤ N) (x : Fin n → R) (r : R) :
    HasSum (fun y : suffixFiber h x => historyWeight P N r y.val) (historyWeight P n r x) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (appendFiberEquiv x l).hasSum_iff.mp (historyWeight_marginal P x l r)

end RowObservation
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.Frobenius
namespace NilpotentActions.RowObservation
variable {R Z : Type*} [Fintype Z] (P : ℕ → RowObservation R) {k h n N : ℕ}

theorem rowLabelEnergy_nonneg (f : (Fin N → R) → Matrix Z Z ℂ) :
    0 ≤ rowLabelEnergy P f :=
  fun _ => tsum_nonneg (fun _ => mul_nonneg (historyWeight_pos P _ _ _).le
    (matrixHSsq_nonneg _))

theorem rowLabelEnergy_sum {t : ℝ} (ht : 0 < t) {f : (Fin (k+1) → R) → Matrix Z Z ℂ}
    (hs : Summable (historySquare P t f)) :
    (∀ r, Summable (fun y => historyWeight P (k+1) r y * matrixHSsq (f y))) ∧
    Summable (rowLabelEnergy P f) ∧
    t * (∑' r, rowLabelEnergy P f r) = ∑' y, historySquare P t f y := by
  let g := fun z : (Fin (k+1) → R) × R => historyWeight P (k+1) z.2 z.1 * matrixHSsq (f z.1)
  have hg (y) : HasSum (fun r => g (y,r)) (historyMass P y * matrixHSsq (f y)) :=
    (historyWeight_summable P y).hasSum.mul_right _
  have h₀ : 0 ≤ g := fun _ => mul_nonneg (historyWeight_pos P _ _ _).le (matrixHSsq_nonneg _)
  have hu : Summable g := by
    refine (summable_prod_of_nonneg h₀).mpr ⟨fun y => (hg y).summable,?_⟩
    simpa only [historySquare,mul_div_cancel_left₀ _ ht.ne',fun y => (hg y).tsum_eq]
      using hs.div_const t
  refine ⟨hu.prod_symm.prod_factor,hu.prod_symm.prod,?_⟩
  have he : (∑' r, rowLabelEnergy P f r) = ∑' z, g z :=
    hu.prod_symm.tsum_prod.symm.trans ((Equiv.prodComm _ _).tsum_eq g)
  rw [he,hu.tsum_prod,← tsum_mul_left]
  exact tsum_congr fun y => congrArg (t * ·) (hg y).tsum_eq

/-- Only the prefix density changes between the two row averages.
The appended observations have total mass one on each prefix. -/
theorem rowLabelMean_sub_prefix {f : (Fin N → R) → Matrix Z Z ℂ}
    (p : n ≤ N) (hc : ∀ x y, takeLabels p x = takeLabels p y → f x = f y)
    (hf : ∀ r, Summable (fun y => historyWeight P N r y * matrixHSsq (f y)))
    (r r' : R) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, |historyWeight P n r' x / historyWeight P n r x - 1| ≤ C) :
    matrixHSsq (rowLabelMean P f r' - rowLabelMean P f r) ≤ C^2 * rowLabelEnergy P f r := by
  let b := fun x => historyWeight P n r' x / historyWeight P n r x - 1
  let g := fun y => (historyWeight P N r y * b (takeLabels p y)) • f y
  have hsub := (rowLabelMean_sq P (hf r')).1.hasSum.sub (rowLabelMean_sq P (hf r)).1.hasSum
  obtain ⟨hs,hu⟩ := matrixHSsq_labelSum (fun i => (historyWeight_pos P N r i).le)
    (historyWeight_labels P N r) hC (fun i => h (takeLabels p i)) (hf r)
  have he : (∑' y, g y) = rowLabelMean P f r' - rowLabelMean P f r := by
    refine (hs.hasSum.tsum_fiberwise (takeLabels p)).tsum_eq.symm.trans
      ((tsum_congr ?_).trans (hsub.tsum_fiberwise (takeLabels p)).tsum_eq)
    intro x
    let y₀ : Fin N → R := fun i => if hi : i.val < n then x ⟨i.val,hi⟩ else r
    have h₀ : takeLabels p y₀ = x := by
      funext i
      simp only [takeLabels,y₀,Fin.val_castLE,dite_eq_left i.isLt]
    have hx (y : suffixFiber p x) : takeLabels p y.val = x := y.property
    have hy (y : suffixFiber p x) : f y.val = f y₀ := hc _ _ ((hx y).trans h₀.symm)
    change (∑' y : suffixFiber p x, g y.val) = ∑' y : suffixFiber p x,
      (historyWeight P N r' y.val • f y.val - historyWeight P N r y.val • f y.val)
    simp only [g,hx,hy]
    rw [(((historyWeight_fiber P p x r).mul_right (b x)).smul_const (f y₀)).tsum_eq,
      (((historyWeight_fiber P p x r').smul_const (f y₀)).sub
        ((historyWeight_fiber P p x r).smul_const (f y₀))).tsum_eq,← sub_smul]
    rw [show historyWeight P n r x * b x = historyWeight P n r' x - historyWeight P n r x by
      unfold b
      rw [mul_sub,mul_div_cancel₀ _ (historyWeight_pos P n r x).ne',mul_one]]
  rw [← he]
  exact hu

theorem lagDifference_prefix (U : Finset ℤ) (F : R × ℤ → ℂ) (k h : ℕ)
    (x y : Fin (k+1) → R) (he : takeLabels (show k-h+1 ≤ k+1 by omega) x = takeLabels
      (show k-h+1 ≤ k+1 by omega) y) :
    lagDifference P U F k h x = lagDifference P U F k h y := by
  have hg (l : ℕ) (hl : h ≤ l) :
      gramLag P x (columnData F U) l = gramLag P y (columnData F U) l := by
    have ht : takeLabels (show k-l+1 ≤ k+1 by omega) x =
        takeLabels (show k-l+1 ≤ k+1 by omega) y := by
      funext i
      exact congrFun he ⟨i.val,by omega⟩
    unfold gramLag
    split
    · exact congrArg (fun z => conditionalGram P z (columnData F U)) ht
    · rfl
  rw [lagDifference,lagDifference,hg h le_rfl,hg (h+1) (by omega)]

end NilpotentActions.RowObservation
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions
open RowObservation

variable {R : Type*} {k : ℕ} (P : ℕ → RowObservation R) (U : Finset ℤ) (F : R × ℤ → ℂ)

/-- Return to the physical row by averaging over the observations at that row. -/
def physicalGram (k : ℕ) :=
  rowLabelMean P (fun y : Fin (k+1) → R => conditionalGram P y (columnData F U))

theorem physicalGram_lags (k : ℕ)
    (hf : ∀ h ∈ range (k+1), ∀ r,
      Summable (fun y => historyWeight P (k+1) r y * matrixHSsq (lagDifference P U F k h y)))
    (r : R) :
    physicalGram P U F k r = ∑ h ∈ range (k+1), rowLabelMean P (lagDifference P U F k h) r := by
  have hs := hasSum_sum (s := range (k+1))
    (f := fun h y => historyWeight P (k+1) r y • lagDifference P U F k h y)
    (a := fun h => rowLabelMean P (lagDifference P U F k h) r)
    (fun h hh => (rowLabelMean_sq P (hf h hh r)).1.hasSum)
  refine (tsum_congr ?_).trans hs.tsum_eq
  intro y
  rw [← Finset.smul_sum]
  simp only [lagDifference,sum_range_sub' (fun h => gramLag P y (columnData F U) h),
    gramLag_zero,gramLag_current,sub_zero]

set_option maxHeartbeats 800000 in
theorem physicalGram_column {t A B W : ℝ} (ht : 0 < t) (hA : 0 < A) (hB : 0 < B)
    (hW : 0 < W) {w : ℕ → ℝ} (hw : ∀ h, 0 < w h)
    (hw' : (∑ h ∈ range (k+1), w h) ≤ W)
    {p u : R × R → ℝ} (e : R ≃ R) (hp : 0 ≤ p)
    (hm : PairMarginals (fun z => p z * u z ^ 2) B)
    (hs : ∀ h ∈ range (k+1), Summable (historySquare P t (lagDifference P U F k h)))
    (hu : ∀ h ∈ range (k+1),
      let f := lagDifference P U F k h
      (∀ r, Summable (fun y => historyWeight P (k+1) r y * matrixHSsq (f y))) →
      ∀ z : R × R, p z ≠ 0 →
      matrixHSsq (rowLabelMean P f (e z.2) - rowLabelMean P f (e z.1)) ≤
        A * (w h)^2 * u z ^ 2 * (rowLabelEnergy P f (e z.2) + rowLabelEnergy P f (e z.1))) :
    let g := fun z : R × R => t * (p z * matrixHSsq
      (physicalGram P U F k (e z.2) - physicalGram P U F k (e z.1)))
    Summable g ∧ (∑' z, g z) ≤ W * A * (2*B) * ∑ h ∈ range (k+1), w h *
      ∑' y, historySquare P t (lagDifference P U F k h) y := by
  intro g
  let f := lagDifference P U F k
  let d := fun h (z : R × R) => rowLabelMean P (f h) (e z.2) - rowLabelMean P (f h) (e z.1)
  let a := fun h (z : R × R) => W*t*p z * (matrixHSsq (d h z) / w h)
  have he (h) (hh : h ∈ range (k+1)) := rowLabelEnergy_sum P ht (hs h hh)
  have ha (h) (z) : 0 ≤ a h z := mul_nonneg (mul_nonneg (by positivity) (hp z))
    (div_nonneg (matrixHSsq_nonneg _) (hw h).le)
  have hl (h) (hh : h ∈ range (k+1)) : Summable (a h) ∧ (∑' z, a h z) ≤
      W * A * (2*B) * (w h * ∑' y, historySquare P t (f h) y) := by
    obtain ⟨hf,hsum,hval⟩ := he h hh
    let E := rowLabelEnergy P (f h)
    let b := fun z : R × R => p z * u z ^ 2 * (E (e z.2) + E (e z.1))
    obtain ⟨hsb,hb⟩ := hm.energy e (rowLabelEnergy_nonneg P (f h)) hsum
    have hw₀ := hw h
    have hbound (z : R × R) : a h z ≤ W*t*A*w h * b z := by
      by_cases hz : p z = 0
      · simp [a,b,hz]
      have hp₀ := hp z
      refine (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hu h hh hf z hz) hw₀.le)
        (mul_nonneg (mul_nonneg hW.le ht.le) hp₀)).trans_eq ?_
      change W*t*p z * (A*w h^2*u z^2*(E (e z.2) + E (e z.1)) / w h) = _
      unfold b
      field_simp
    have hsa := (hsb.mul_left (W*t*A*w h)).of_nonneg_of_le (ha h) hbound
    refine ⟨hsa,(hsa.tsum_le_tsum hbound (hsb.mul_left (W*t*A*w h))).trans ?_⟩
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ W*t*A*w h)).trans_eq ?_
    change t * (∑' r, rowLabelEnergy P (f h) r) = ∑' y, historySquare P t (f h) y at hval
    rw [← hval]
    ring
  have hgt (z : R × R) : g z ≤ ∑ h ∈ range (k+1), a h z := by
    have hp₀ := hp z
    unfold g
    rw [physicalGram_lags P U F k (fun h hh => (he h hh).1),
      physicalGram_lags P U F k (fun h hh => (he h hh).1),← sum_sub_distrib]
    have hcs := matrixHSsq_sum_le (range (k+1)) (fun h => d h z) (fun h _ => hw h)
    have hcs' := hcs.trans (mul_le_mul_of_nonneg_right hw' (sum_nonneg fun h _ =>
      div_nonneg (matrixHSsq_nonneg _) (hw h).le))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs' hp₀) ht.le).trans_eq ?_
    unfold a
    rw [← mul_sum]
    ring
  have htot := hasSum_sum (s := range (k+1)) (f := a) (a := fun h => ∑' z, a h z)
    (fun h hh => (hl h hh).1.hasSum)
  have hg := htot.summable.of_nonneg_of_le
    (fun z => mul_nonneg ht.le (mul_nonneg (hp z) (matrixHSsq_nonneg _))) hgt
  refine ⟨hg,(hg.tsum_le_tsum hgt htot.summable).trans ?_⟩
  rw [htot.tsum_eq,mul_sum]
  exact sum_le_sum fun h hh => (hl h hh).2

end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

/-- The first logarithmically many weights are one. Afterwards each
weight controls both the scale ratio and its degree root. -/
theorem lagWeights {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ {R L : ℝ}, 1 ≤ R → 2 ≤ L → ∃ w : ℕ → ℝ,
    (∀ h, 0 < w h) ∧ (∀ k, (∑ h ∈ range k, w h) ≤ B * (1+Real.log R)) ∧
    (∀ h, w h < 1 → (R*(L⁻¹)^h)^a ≤ w h ∧ R*(L⁻¹)^h ≤ w h) := by
  let q := (1/2:ℝ)^a
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have hq₂ : (1/2:ℝ) ≤ q := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/2) (by norm_num) ha₁
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg : 0 < (1-q)⁻¹ := inv_pos.mpr (sub_pos.mpr hq')
  refine ⟨(Real.log 2)⁻¹ + 1 + (1-q)⁻¹,by positivity,?_⟩
  intro R L hR hL
  have hr := Real.log_nonneg hR
  let H := ⌈Real.log R / Real.log 2⌉₊
  have hH : (H:ℝ) ≤ Real.log R / Real.log 2 + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hr hl.le)).le
  have hR' : R ≤ (2:ℝ)^H := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]
    exact (div_le_iff₀ hl).mp (Nat.le_ceil _)
  let w := fun h : ℕ => q^(h-H)
  refine ⟨w,fun h => pow_pos hq _,?_,?_⟩
  · intro k
    have ht : (∑ h ∈ range k, q^h) ≤ (1-q)⁻¹ :=
      ((summable_geometric_of_lt_one hq.le hq').sum_le_tsum _ (fun j _ =>
        pow_nonneg hq.le j)).trans_eq (tsum_geometric_of_lt_one hq.le hq')
    have he : (∑ h ∈ range H, w h) = H := by
      rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun i hi => by
        simp [w,Nat.sub_eq_zero_of_le (mem_range.mp hi).le]),sum_const,card_range,nsmul_eq_mul,mul_one]
    refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left k H))
      (fun i _ _ => (pow_pos hq _).le)).trans ?_
    rw [sum_range_add,he]
    simp only [Nat.add_sub_cancel_left]
    refine (add_le_add hH ht).trans ?_
    rw [div_eq_mul_inv]
    nlinarith [mul_nonneg hg.le hr,inv_pos.mpr hl]
  · intro h hh
    have hH' : H ≤ h := by
      by_contra! h'
      simp only [w,Nat.sub_eq_zero_of_le h'.le,pow_zero,lt_self_iff_false] at hh
    have hx : R*(L⁻¹)^h ≤ (1/2:ℝ)^(h-H) := by
      calc
        _ ≤ (2:ℝ)^H * ((2:ℝ)⁻¹)^h := mul_le_mul hR'
          (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num : (0:ℝ) < 2) hL) _) (by positivity) (by positivity)
        _ = _ := by
          conv_lhs => rhs; arg 2; rw [← Nat.add_sub_of_le hH']
          rw [pow_add,← mul_assoc,← mul_pow,mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
            one_pow,one_mul,one_div]
    refine ⟨(Real.rpow_le_rpow (by positivity) hx ha.le).trans_eq ?_,
      hx.trans (pow_le_pow_left₀ (by norm_num) hq₂ _)⟩
    unfold w q
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2),mul_comm ((h-H:ℕ):ℝ)]

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel
open RowObservation
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- At lag `h`, allow a pair-dependent factor `u` in the radius.
The resulting loss `u²` can be integrated against either marginal. -/
def LagRowBound (A : ℝ) {L K : ℕ} (hL : 2 ≤ L) (R : ℝ) (w : ℕ → ℝ)
    (side : ProductTileSide) (F : ℕ → M.EntryKernel) : Prop :=
  ∀ k ≤ K, ∀ h ≤ k, ∀ j,
    let P := M.gridObservations side hL K k j
    let f := lagDifference P (parentColumn L K k j) (F k) k h
    (∀ r, Summable (fun y => historyWeight P (k+1) r y * matrixHSsq (f y))) →
    ∀ r r' u, 1 ≤ u →
    M.observationDistance side (j * scale L K k) r r' ≤ R*u*scale L K k →
    matrixHSsq (rowLabelMean P f r' - rowLabelMean P f r) ≤
      A * (w h)^2 * u^2 * (rowLabelEnergy P f r' + rowLabelEnergy P f r)

variable [M.AxisLaws]

theorem lagRowBound :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ {L : ℕ} (hL : 2 ≤ L),
      ∃ w : ℕ → ℝ, (∀ h, 0 < w h) ∧ (∀ k, (∑ h ∈ range k, w h) ≤ B * (1+Real.log R)) ∧
      ∀ K side F, M.LagRowBound (K := K) A hL R w side F := by
  let a := (d:ℝ)⁻¹
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast (M.positive M.xIndex).trans_le (M.bound M.xIndex)
  have ha : 0 < a := inv_pos.mpr (zero_lt_one.trans_le hd)
  have ha₁ : a ≤ 1 := inv_le_one_of_one_le₀ hd
  obtain ⟨B,hB,hweights⟩ := lagWeights ha ha₁
  obtain ⟨C,hC,hc⟩ := M.historyRatio
  refine ⟨2+C^2,B,by positivity,hB,?_⟩
  intro R hR L hL
  have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨w,hw,hw',hw₀⟩ := hweights hR hl
  refine ⟨w,hw,hw',?_⟩
  intro K side F k hk h hh j P f hf r r' u hu hr
  have hp := rowLabelEnergy_nonneg P f
  have hw₁ := hw h
  by_cases hlarge : 1 ≤ u * w h
  · refine (matrixHSsq_sub_le_two _ _).trans ?_
    apply mul_le_mul _ (add_le_add (rowLabelMean_sq P (hf r')).2 (rowLabelMean_sq P (hf r)).2)
      (add_nonneg (matrixHSsq_nonneg _) (matrixHSsq_nonneg _)) (by positivity)
    calc
      (2:ℝ) ≤ (2+C^2) * (u*w h)^2 := (le_add_of_nonneg_right (sq_nonneg C)).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlarge))
      _ = _ := by ring
  · have hsmall := lt_of_not_ge hlarge
    have hsmall' : w h < 1 := (le_mul_of_one_le_left hw₁.le hu).trans_lt hsmall
    obtain ⟨hx,hy⟩ := hw₀ h hsmall'
    have he : R*u*((L:ℝ)⁻¹)^h = u*(R*((L:ℝ)⁻¹)^h) := by ring
    have hm : R*u*((L:ℝ)⁻¹)^h ≤ 1 := by
      rw [he]
      exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans hsmall.le
    let z : ℤ := j * scale L K k
    have hpath := observationColumnPath hL hk z
    have hr' : M.observationDistance side (observationColumn L K z k) r r' ≤ R*u*scale L K k := by
      rw [show observationColumn L K z k = z from observationColumn_left hL K k j]
      exact hr
    have hb : (R*u*((L:ℝ)⁻¹)^h)^a ≤ u * w h := by
      rw [he,Real.mul_rpow (by positivity) (by positivity)]
      apply mul_le_mul _ hx (by positivity) (by positivity)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu ha₁
    have hratio (m : Fin (k-h+1) → M.IncidenceRow) :
        |historyWeight P _ r' m / historyWeight P _ r m - 1| ≤ C * (u * w h) :=
      (hc side (observationColumn L K z) hpath.1 hl k h hh hpath.2 r r' m (R*u) hr' hm).trans
        (mul_le_mul_of_nonneg_left hb hC.le)
    refine (rowLabelMean_sub_prefix P _ (lagDifference_prefix P _ _ k h) hf r r'
      (by positivity) hratio).trans ?_
    refine mul_le_mul ?_ (le_add_of_nonneg_left (hp r')) (hp r) (by positivity)
    calc
      (C * (u * w h))^2 = C^2 * w h^2 * u^2 := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by norm_num)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem sum_level_lag (K : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ k ∈ range (K+1), ∑ h ∈ range (k+1), f h k) =
      ∑ h ∈ range (K+1), ∑ k ∈ Ico h (K+1), f h k := by
  have hh (k) (hk : k ∈ range (K+1)) :
      range (k+1) = (range (K+1)).filter (fun h => h ≤ k) := by
    ext h
    simp only [mem_range,mem_filter] at hk ⊢
    omega
  have he (h) : Ico h (K+1) = (range (K+1)).filter (fun k => h ≤ k) := by
    ext k
    simp only [mem_range,mem_Ico,mem_filter,and_comm]
  calc
    _ = ∑ k ∈ range (K+1), ∑ h ∈ range (K+1), if h ≤ k then f h k else 0 := by
      refine sum_congr rfl fun k hk => ?_
      rw [hh k hk,sum_filter]
    _ = _ := by rw [sum_comm]; simp only [he,sum_filter]

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {side : ProductTileSide} {L K k : ℕ} {hL : 2 ≤ L} {F : ℕ → M.EntryKernel}
  {R A B W : ℝ} {w : ℕ → ℝ}

abbrev GridPair := ℕ → ℤ → M.IncidenceRow × M.IncidenceRow → ℝ
abbrev GridRelabel := ℕ → ℤ → M.IncidenceRow ≃ M.IncidenceRow

/-- A pair measure at each level and column. It may be transported
through a separate bijection at each of these indices. -/
structure WeightedRowMeasure (side : ProductTileSide) (L K : ℕ)
    (R B : ℝ) (p u : M.GridPair) (e : M.GridRelabel) : Prop where
  nonneg : ∀ k ≤ K, ∀ j, 0 ≤ p k j
  marginals : ∀ k ≤ K, ∀ j, PairMarginals (fun z => p k j z * u k j z ^ 2) B
  weight : ∀ k ≤ K, ∀ j z, 1 ≤ u k j z
  support : ∀ k ≤ K, ∀ j z, p k j z ≠ 0 →
    M.observationDistance side (j * scale L K k) (e k j z.1) (e k j z.2) ≤
      R * u k j z * scale L K k

def rowPairLayer (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (F : ℕ → M.EntryKernel) (p : M.GridPair) (e : M.GridRelabel)
    (k : ℕ) (z : ℤ × (M.IncidenceRow × M.IncidenceRow)) : ℝ :=
  let A := physicalGram (M.gridObservations side hL K k z.1) (parentColumn L K k z.1) (F k) k
  (scale L K k:ℝ) * (p k z.1 z.2 * matrixHSsq (A (e k z.1 z.2.2) - A (e k z.1 z.2.1)))

variable {p u : M.GridPair} {e : M.GridRelabel}

set_option maxHeartbeats 800000 in
theorem rowPairLayer_bound (hA : 0 < A) (hB : 0 < B) (hW : 0 < W) (hw : ∀ h, 0 < w h)
    (hw' : (∑ h ∈ range (k+1), w h) ≤ W) (hk : k ≤ K)
    (hb : M.LagRowBound (K := K) A hL R w side F)
    (hp : M.WeightedRowMeasure side L K R B p u e)
    (hs : ∀ h ∈ range (k+1), Summable (M.lagSquareLayer side hL K F h k)) :
    Summable (M.rowPairLayer side hL K F p e k) ∧
    (∑' z, M.rowPairLayer side hL K F p e k z) ≤ W*A*(2*B) *
      ∑ h ∈ range (k+1), w h * ∑' z, M.lagSquareLayer side hL K F h k z := by
  have ht : 0 < (scale L K k:ℝ) := by exact_mod_cast truncationScale_pos hL K k
  let b := fun h (j : ℤ) => w h * ∑' y, M.lagSquareLayer side hL K F h k (j,y)
  have hsum := hasSum_sum (s := range (k+1)) (f := b)
    (a := fun h => w h * ∑' z, M.lagSquareLayer side hL K F h k z) (by
      intro h hh
      rw [(hs h hh).tsum_prod]
      exact (hs h hh).prod.hasSum.mul_left _)
  have hn : 0 ≤ M.rowPairLayer side hL K F p e k :=
    fun z => mul_nonneg ht.le (mul_nonneg (hp.nonneg k hk _ _) (matrixHSsq_nonneg _))
  have hg := sumCost_product hn (hsum.summable.mul_left (W*A*(2*B))) (by
    intro j
    refine physicalGram_column (M.gridObservations side hL K k j) (parentColumn L K k j)
      (F k) ht hA hB hW hw hw' (e k j) (hp.nonneg k hk j) (hp.marginals k hk j)
      (fun h hh => (hs h hh).prod_factor j) ?_
    intro h hh f hf z hz
    exact hb k hk h (Nat.le_of_lt_succ (mem_range.mp hh)) j hf _ _ _
      (hp.weight k hk j z) (hp.support k hk j z hz))
  refine ⟨hg.1,hg.2.trans_eq ?_⟩
  rw [tsum_mul_left,hsum.tsum_eq]

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- A weighted form of the nearby row estimate. The additional radius
factor `u` can vary with the pair provided that its second moment against
each marginal is at most `B`. -/
theorem weightedRowSquare {L : ℕ} (hL : 2 ≤ L) {C E : ℝ} (hC : 0 < C) (hE : 0 < E) :
    ∃ H : ℝ, 0 < H ∧ ∀ (side : ProductTileSide) {K : ℕ}
    {F : ℕ → M.EntryKernel} {σ V : ℝ}, M.GramGridEstimates side hL K F σ V C E →
    ∀ {R B : ℝ}, 1 ≤ R → 0 < B → ∀ {p u : M.GridPair} {e : M.GridRelabel},
    M.WeightedRowMeasure side L K R B p u e →
    (∀ k ≤ K, Summable (M.rowPairLayer side hL K F p e k)) ∧
    (∑ k ∈ range (K+1), ∑' z, M.rowPairLayer side hL K F p e k z) ≤
      H * B * (1+Real.log R)^2 * σ^2 * V := by
  obtain ⟨A,D,hA,hD,h⟩ := M.lagRowBound
  let T := 2*C + 2*L*C*E
  have hT : 0 < T := by unfold T; positivity
  refine ⟨D^2*A*2*T,by positivity,?_⟩
  intro side K F σ V hb R B hR hB p u e hp
  obtain ⟨w,hw,hs,hg⟩ := h hR hL
  let W := D * (1+Real.log R)
  have hW : 0 < W := by have := Real.log_nonneg hR; unfold W; positivity
  have hu (k) (hk : k ≤ K) := M.rowPairLayer_bound hA hB hW hw (hs (k+1)) hk
    (hg K side F) hp (fun i hi => (M.lagSquareSum hb i).1 k
      (mem_Ico.mpr ⟨Nat.le_of_lt_succ (mem_range.mp hi),Nat.lt_succ_of_le hk⟩))
  refine ⟨fun k hk => (hu k hk).1,?_⟩
  let f := fun i k => ∑' z, M.lagSquareLayer side hL K F i k z
  have hv := hb.positive
  have hsum : (∑ k ∈ range (K+1), ∑ i ∈ range (k+1), w i * f i k) ≤ W * (T*σ^2*V) := by
    rw [sum_level_lag K (fun i k => w i * f i k)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs (K+1)) (by positivity : 0 ≤ T*σ^2*V))
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (M.lagSquareSum hb i).2 (hw i).le
  refine (sum_le_sum (fun k hk => (hu k (Nat.le_of_lt_succ (mem_range.mp hk))).2)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ W*A*(2*B))).trans_eq ?_
  unfold W
  ring

/-- Comparison of nearby rows. No compatibility between
the pair measures at distinct levels or columns is required. -/
theorem nearRowSquare {L : ℕ} (hL : 2 ≤ L) {C E : ℝ} (hC : 0 < C) (hE : 0 < E) :
    ∃ H : ℝ, 0 < H ∧ ∀ (side : ProductTileSide) {K : ℕ}
    {F : ℕ → M.EntryKernel} {σ V : ℝ}, M.GramGridEstimates side hL K F σ V C E →
    ∀ {R : ℝ}, 1 ≤ R → ∀ p : M.GridPair,
    (∀ k ≤ K, ∀ j, PairMarginals (p k j) 1) →
    (∀ k ≤ K, ∀ j z, p k j z ≠ 0 →
      M.observationDistance side (j * scale L K k) z.1 z.2 ≤ R * scale L K k) →
    let g := M.rowPairLayer side hL K F p (fun _ _ => Equiv.refl _)
    (∀ k ≤ K, Summable (g k)) ∧
    (∑ k ∈ range (K+1), ∑' z, g k z) ≤ H * (1+Real.log R)^2 * σ^2 * V := by
  obtain ⟨H,hH,h⟩ := M.weightedRowSquare hL hC hE
  refine ⟨H,hH,?_⟩
  intro side K F σ V hb R hR p hp hs g
  have hm : M.WeightedRowMeasure side L K R 1 p (fun _ _ _ => 1) (fun _ _ => Equiv.refl _) := by
    refine ⟨fun k hk j => (hp k hk j).nonneg,?_,fun _ _ _ _ => le_rfl,?_⟩
    · simpa only [one_pow,mul_one] using hp
    · simpa only [Equiv.refl_apply,mul_one] using hs
  simpa only [mul_one] using h side hb hR zero_lt_one hm

/-- Both choices of row space for the truncated kernels, with the same
constant for every scale count and radius. -/
theorem truncateLevels_nearRowSquare :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∃ H : ℝ, 0 < H ∧
    ∀ (side : ProductTileSide) {D K : ℕ}, scale L K 0 ≤ D →
    ∀ (F : M.EntryKernel), M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → ∀ {R : ℝ}, 1 ≤ R → ∀ p : M.GridPair,
    (∀ k ≤ K, ∀ j, PairMarginals (p k j) 1) →
    (∀ k ≤ K, ∀ j z, p k j z ≠ 0 →
      M.observationDistance side (j * scale L K k) z.1 z.2 ≤ R * scale L K k) →
    let g := M.rowPairLayer side hL K (M.gramTileKernel side hL K F σ) p (fun _ _ => Equiv.refl _)
    let V := M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension
    (∀ k ≤ K, Summable (g k)) ∧
    (∑ k ∈ range (K+1), ∑' z, g k z) ≤ H * (1+Real.log R)^2 * σ^2 * V := by
  obtain ⟨L₀,hL₀,h⟩ := M.truncateLevels_gramEstimates
  refine ⟨L₀,hL₀,?_⟩
  intro L hL hl
  obtain ⟨C,E,hC,hE,hu⟩ := h hL hl
  obtain ⟨H,hH,hb⟩ := M.nearRowSquare hL hC hE
  refine ⟨H,hH,?_⟩
  intro side D K hD F hF hmax σ hσ R hR p hp hs
  exact hb side (hu side hD F hF hmax hσ) hR p hp hs

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel
open RowObservation

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {L K : ℕ}

/-- At each level and column, the history law uses its own ancestor path. -/
def gridPosteriorPair (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ) : M.GridPair :=
  fun k j => posteriorPair (M.gridObservations side hL K k j) k

def gridRowRadius (side : ProductTileSide) (L K : ℕ) : M.GridPair :=
  fun k j z => max 1 (M.observationDistance side (j * scale L K k) z.1 z.2 / scale L K k)

/-- A counting bijection in each column, with uniform distortion at distances
at or above the column scale. -/
def RowDistanceBound (source target : ProductTileSide) (L K : ℕ) (A : ℝ) (e : M.GridRelabel) :
    Prop :=
  ∀ k ≤ K, ∀ j r s, ∀ x : ℝ, 1 ≤ x →
    M.observationDistance source (j * scale L K k) r s ≤ x * scale L K k →
    M.observationDistance target (j * scale L K k) (e k j r) (e k j s) ≤ A*x*scale L K k

theorem rowDistanceBound_refl (side : ProductTileSide) (L K : ℕ) :
    M.RowDistanceBound side side L K 1 (fun _ _ => Equiv.refl _) := by
  intro k _ j r s x _ h
  simpa only [Equiv.refl_apply,one_mul] using h

theorem gridPosteriorPair_marginals (side : ProductTileSide) (hL : 2 ≤ L) (K k : ℕ) (j : ℤ) :
    PairMarginals (M.gridPosteriorPair side hL K k j) 1 :=
  posteriorPair_marginals _ _

variable [M.AxisLaws]

theorem gridPosteriorPair_tail :
    ∃ L₀ B a : ℝ, 2 ≤ L₀ ∧ 0 < B ∧ 0 < a ∧
    ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∀ (side : ProductTileSide) (K k : ℕ), k ≤ K →
    ∀ (j : ℤ) (x : ℝ), PairMarginals (fun z =>
      if x * scale L K k < M.observationDistance side (j * scale L K k) z.1 z.2
      then M.gridPosteriorPair side hL K k j z else 0) (B * Real.exp (-a*x)) := by
  obtain ⟨L₀,B,a,hL₀,hB,ha,h⟩ := M.posteriorPairTail
  refine ⟨L₀,B,a,hL₀,hB,ha,?_⟩
  intro L hL hl side K k hk j x
  have hpath := observationColumnPath hL hk (j * scale L K k)
  have hu := h side _ hpath.1 hl k hpath.2 x
  dsimp only at hu
  rw [observationColumn_left hL] at hu
  exact hu

/-- A common history allows pairs of
arbitrary distance. Their second moments bound the weighted marginals. -/
theorem gridPosteriorPair_weighted :
    ∃ L₀ B : ℝ, 2 ≤ L₀ ∧ 0 < B ∧
    ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∀ (source target : ProductTileSide)
      (K : ℕ) {A : ℝ} {e : M.GridRelabel}, M.RowDistanceBound source target L K A e →
    M.WeightedRowMeasure target L K A B (M.gridPosteriorPair source hL K)
      (M.gridRowRadius source L K) e := by
  obtain ⟨L₀,B,a,hL₀,hB,ha,h⟩ := M.posteriorPairExponential
  refine ⟨L₀,(1+(2/a)^2)*B,hL₀,by positivity,?_⟩
  intro L hL hl source target K A e he
  refine ⟨fun k _ j => (M.gridPosteriorPair_marginals source hL K k j).nonneg,?_,
    fun _ _ _ _ => le_max_left _ _,?_⟩
  · intro k hk j
    have hpath := observationColumnPath hL hk (j * scale L K k)
    have hu := h source _ hpath.1 hl k hpath.2
    dsimp only at hu
    rw [observationColumn_left hL] at hu
    exact PairMarginals.exp_secondMoment
      (D := fun z => M.observationDistance source (j * scale L K k) z.1 z.2 / scale L K k)
      (M.gridPosteriorPair_marginals source hL K k j).nonneg ha
      (fun _ => div_nonneg (M.observationDistance_nonneg _ _ _ _) (Nat.cast_nonneg _)) hu
  · intro k hk j z _
    have ht : 0 < (scale L K k:ℝ) := by exact_mod_cast truncationScale_pos hL K k
    exact he k hk j z.1 z.2 _ (le_max_left _ _) ((div_le_iff₀ ht).mp (le_max_right _ _))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {L K k : ℕ}

abbrev GridShift := ℕ → ℤ → M.Slice (0:ℤ)

/-- The shifts may be chosen independently, subject only to their size. -/
def ShiftBound (L K : ℕ) (C : ℝ) (h : M.GridShift) : Prop :=
  ∀ k ≤ K, ∀ j, M.latticeGauge (h k j).val ≤ C * scale L K k

def gridRowMap (L K : ℕ) (h : M.GridShift) : M.GridRelabel :=
  fun k j => M.rowIdentification (j * scale L K k) (h k j)

def childRowMap (K : ℕ) (e : M.GridRelabel) (i : ChildOffset L) : M.GridRelabel :=
  fun k j => if k < K then e (k+1) (childColumnIndex j i) else e k j

def inverseRowMap (e : M.GridRelabel) : M.GridRelabel := fun k j => (e k j).symm

theorem childRowMap_apply (hk : k < K) (e : M.GridRelabel) (j : ℤ) (i : ChildOffset L) :
    M.childRowMap K e i k j = e (k+1) (childColumnIndex j i) := by
  rw [childRowMap,ite_eq_left hk]

/-- The distance bound for a row map and its inverse. -/
def RowMapBound (L K : ℕ) (A : ℝ) (e : M.GridRelabel) : Prop :=
  M.RowDistanceBound .P .S L K A e ∧ M.RowDistanceBound .S .P L K A (M.inverseRowMap e)

theorem childEndpoint_le (hL : 2 ≤ L) (hk : k < K) (j : ℤ) (i : ChildOffset L) :
    |((childColumnIndex j i * scale L K (k+1):ℤ):ℝ) - ((j * scale L K k:ℤ):ℝ)| ≤
      (scale L K k:ℝ) := by
  let z := childColumnIndex j i * (scale L K (k+1):ℤ)
  have hz : z ∈ parentColumn L K k j := childColumn_subset hL hk j i
    (tileInterval_left (truncationScale_pos hL K (k+1)) _)
  have hu := (observationColumnPath hL hk z).2.endpoint k (Nat.le_succ k)
  rw [observationColumn_of_mem hL hz k le_rfl,observationColumn_left hL] at hu
  rw [observationColumn_left hL] at hu
  exact hu

variable [M.AxisLaws] {C : ℝ} {h : M.GridShift}

theorem gridRowMap_bound (hh : M.ShiftBound L K C h) :
    M.RowMapBound L K (M.rowDistortion C) (M.gridRowMap L K h) := by
  have hu (k) (hk : k ≤ K) (j : ℤ) := M.rowIdentification_distance
    (c := j * scale L K k) (b := j * scale L K k) (by simp) (hh k hk j)
  exact ⟨fun k hk j r s _ hx => (hu k hk j r s hx).1,
    fun k hk j r s _ hx => (hu k hk j r s hx).2⟩

theorem childRowMap_bound (hL : 2 ≤ L) (hC : 0 ≤ C) (hh : M.ShiftBound L K C h)
    (i : ChildOffset L) :
    M.RowMapBound L K (M.rowDistortion C) (M.childRowMap K (M.gridRowMap L K h) i) := by
  have hu (k) (hk : k < K) (j : ℤ) := by
    have hs : (scale L K (k+1):ℝ) ≤ scale L K k := by
      rw [scale_succ_mul hk,Nat.cast_mul]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.mpr (by omega))
    have ht := (hh (k+1) hk (childColumnIndex j i)).trans (mul_le_mul_of_nonneg_left hs hC)
    exact M.rowIdentification_distance (childEndpoint_le hL hk j i) ht
  have hp := M.gridRowMap_bound hh
  constructor
  · intro k hk j r s x hx
    by_cases ht : k < K
    · rw [M.childRowMap_apply ht]
      exact (hu k ht j r s hx).1
    · rw [childRowMap,ite_eq_right ht]
      exact hp.1 k hk j r s x hx
  · intro k hk j r s x hx
    unfold inverseRowMap
    by_cases ht : k < K
    · rw [M.childRowMap_apply ht]
      exact (hu k ht j r s hx).2
    · rw [childRowMap,ite_eq_right ht]
      exact hp.2 k hk j r s x hx

/-- All parent and child identifications have the same distortion
bound in parent coordinates. The bound is uniform in the integer shifts,
the grid and the choice of child. -/
theorem rowIdentification_bounds (hC : 0 ≤ C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {L : ℕ}, 2 ≤ L → ∀ {K : ℕ} {h : M.GridShift},
    M.ShiftBound L K C h →
    let e := M.gridRowMap L K h
    M.RowMapBound L K A e ∧ ∀ i : ChildOffset L, M.RowMapBound L K A (M.childRowMap K e i) :=
  ⟨M.rowDistortion C,M.one_le_rowDistortion hC,fun {L} hL {K h} hh =>
    ⟨M.gridRowMap_bound hh,M.childRowMap_bound hL hC hh⟩⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Z : Type*} [Fintype X] [Fintype Z]

theorem mixedTrace_nonneg {A B : Matrix Z Z ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A*B).trace.re := by
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.star_eq_conjTranspose] at hC
  rw [hC,Matrix.mul_assoc,Matrix.trace_mul_comm]
  exact (hB.mul_mul_conjTranspose_same C).trace_nonneg.1

theorem mixedTrace_norm (A B : Matrix Z Z ℂ) :
    ‖(A*B).trace‖ ≤ matrixHSsq A + matrixHSsq B := by
  rw [Matrix.trace,matrixHSsq,matrixHSsq,sum_comm (f := fun i j => ‖B i j‖^2),← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Matrix.diag_apply,Matrix.mul_apply,← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  nlinarith [sq_nonneg (‖A i j‖ - ‖B j i‖),sq_nonneg ‖A i j‖,sq_nonneg ‖B j i‖]

theorem compression_pos (e : X ↪ Z) (L : ℝ) {A : Matrix Z Z ℂ} (hA : A.PosSemidef) :
    (childMultiplier e L * A * childMultiplier e L).PosSemidef := by
  simpa only [childMultiplier_adjoint] using hA.mul_mul_conjTranspose_same (childMultiplier e L)

section
variable {I R : Type*} {Y : I → Type*} [∀ i, Fintype (Y i)]
  (A B : ∀ i, R → Matrix (Y i) (Y i) ℂ) (e : I → R ≃ R) (t : ℝ)

def physicalSquare (z : I × R) := t * matrixHSsq (A z.1 z.2)

def mixedTrace (z : I × R) :=
  t * (A z.1 z.2 * B z.1 (e z.1 z.2)).trace.re

def mixedTraceCost (z : I × R) :=
  t * ‖(A z.1 z.2 * B z.1 (e z.1 z.2)).trace‖

theorem mixedTraceCost_sum (ht : 0 ≤ t)
    (hA : Summable (physicalSquare A t)) (hB : Summable (physicalSquare B t)) :
    Summable (mixedTraceCost A B e t) ∧
    (∑' z, mixedTraceCost A B e t z) ≤ (∑' z, physicalSquare A t z) +
      ∑' z, physicalSquare B t z := by
  let E := Equiv.prodCongrRight e
  have hs := E.summable_iff.mpr hB
  have hm (z : I × R) : mixedTraceCost A B e t z ≤
      physicalSquare A t z + physicalSquare B t (E z) := by
    refine (mul_le_mul_of_nonneg_left (mixedTrace_norm _ _) ht).trans_eq ?_
    rw [mul_add]
    rfl
  have hg := (hA.add hs).of_nonneg_of_le (fun z => mul_nonneg ht (norm_nonneg _)) hm
  refine ⟨hg,(hg.tsum_le_tsum hm (hA.add hs)).trans_eq ?_⟩
  exact (hA.tsum_add hs).trans (congrArg ((∑' z, physicalSquare A t z) + ·)
    (E.tsum_eq (physicalSquare B t)))

theorem mixedTrace_sum (ht : 0 ≤ t)
    (hp : ∀ i r, (A i r).PosSemidef) (hq : ∀ i r, (B i r).PosSemidef)
    (hA : Summable (physicalSquare A t)) (hB : Summable (physicalSquare B t)) :
    0 ≤ mixedTrace A B e t ∧ Summable (mixedTrace A B e t) ∧
    (∑' z, mixedTrace A B e t z) ≤ (∑' z, physicalSquare A t z) +
      ∑' z, physicalSquare B t z := by
  obtain ⟨hs,hu⟩ := mixedTraceCost_sum A B e t ht hA hB
  have hn : 0 ≤ mixedTrace A B e t := fun _ =>
    mul_nonneg ht (mixedTrace_nonneg (hp _ _) (hq _ _))
  have hb (z) : mixedTrace A B e t z ≤ mixedTraceCost A B e t z :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_re_le_norm _)) ht
  have hg := hs.of_nonneg_of_le hn hb
  exact ⟨hn,hg,(hg.tsum_le_tsum hb hs).trans hu⟩

end
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator
namespace NilpotentActions
open RowObservation

variable {R I : Type*} {Y : I → Type*} [∀ i, Fintype (Y i)] {k : ℕ}

theorem physicalSquare_mean (P : I → ℕ → RowObservation R)
    (f : ∀ i, (Fin (k+1) → R) → Matrix (Y i) (Y i) ℂ)
    {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun z : I × (Fin (k+1) → R) => historySquare (P z.1) t (f z.1) z.2)) :
    let g := physicalSquare (fun i => rowLabelMean (P i) (f i)) t
    Summable g ∧ (∑' z, g z) ≤
      ∑' z : I × (Fin (k+1) → R), historySquare (P z.1) t (f z.1) z.2 := by
  intro g
  have hn : 0 ≤ g := fun _ => mul_nonneg ht.le (matrixHSsq_nonneg _)
  obtain ⟨hg,hu⟩ := sumCost_product hn hs.prod (by
    intro i
    obtain ⟨hf,he,hval⟩ := rowLabelEnergy_sum (P i) ht (f := f i) (hs.prod_factor i)
    have hb (r) : g (i,r) ≤ t * rowLabelEnergy (P i) (f i) r :=
      mul_le_mul_of_nonneg_left (rowLabelMean_sq (P i) (hf r)).2 ht.le
    have hs' := (he.mul_left t).of_nonneg_of_le (fun r => hn (i,r)) hb
    refine ⟨hs',(hs'.tsum_le_tsum hb (he.mul_left t)).trans_eq ?_⟩
    rw [tsum_mul_left]
    exact hval)
  exact ⟨hg,hu.trans_eq hs.tsum_prod.symm⟩

theorem physicalGram_pos (P : ℕ → RowObservation R) (U : Finset ℤ)
    (F : R × ℤ → ℂ) (k : ℕ) (r : R) :
    (physicalGram P U F k r).PosSemidef := by
  unfold physicalGram rowLabelMean
  exact _root_.PosSemidef.tsum fun _ =>
    (conditionalGram_pos _ _ _).smul (historyWeight_pos P _ _ _).le

theorem physicalGram_norm (P : ℕ → RowObservation R) (U : Finset ℤ)
    (F : R × ℤ → ℂ) (k : ℕ) {D : ℝ}
    (h : ∀ m : Fin (k+1) → R, ‖conditionalGram P m (columnData F U)‖ ≤ D) (r : R) :
    Summable (fun m => historyWeight P (k+1) r m • conditionalGram P m (columnData F U)) ∧
      ‖physicalGram P U F k r‖ ≤ D := by
  have hs := (historyWeight_labels P (k+1) r).mul_right D
  have hb (m) : ‖historyWeight P (k+1) r m • conditionalGram P m (columnData F U)‖ ≤
      historyWeight P (k+1) r m * D := by
    have hm := (historyWeight_pos P _ r m).le
    rw [norm_smul,Real.norm_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left (h m) hm
  have hg := hs.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨hg.of_norm,(norm_tsum_le_tsum_norm hg).trans ((hg.tsum_le_tsum hb hs.summable).trans_eq ?_)⟩
  rw [hs.tsum_eq,one_mul]

/-- Replicate an integrable column cost over the finite child offsets,
allowing a new nonnegative cost dominated at each offset. -/
theorem childOffsetCost {X Y : Type*} {L : ℕ} {f : (X × ChildOffset L) × Y → ℝ}
    {g : X × Y → ℝ} (hg : Summable g) (hn : 0 ≤ f)
    (hu : ∀ x i y, f ((x,i),y) ≤ L * g (x,y)) :
    Summable f ∧ (∑' z, f z) ≤ (L:ℝ)^2 * ∑' z, g z := by
  let e : (X × Y) × ChildOffset L ≃ (X × ChildOffset L) × Y := (Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  have hpos : 0 ≤ f ∘ e := fun _ => hn _
  obtain ⟨hs,hb⟩ := sumCost_product hpos (hg.mul_left ((L:ℝ)^2)) (by
    rintro ⟨x,y⟩
    refine ⟨(hasSum_fintype _).summable,?_⟩
    rw [tsum_fintype]
    refine (sum_le_sum (s := univ) (fun i _ => hu x i y)).trans_eq ?_
    rw [sum_const,card_univ,childOffset_card,nsmul_eq_mul,sq,mul_assoc])
  refine ⟨e.summable_iff.mp hs,(e.tsum_eq f).symm.trans_le (hb.trans_eq ?_)⟩
  rw [tsum_mul_left]

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical ComplexOrder Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel
open RowObservation

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {side : ProductTileSide} {L K k : ℕ} {hL : 2 ≤ L} {F : ℕ → M.EntryKernel} {σ V C E : ℝ}

def gridPhysicalGram (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (F : ℕ → M.EntryKernel) (k : ℕ) (j : ℤ) :=
  physicalGram (M.gridObservations side hL K k j) (parentColumn L K k j) (F k) k

def gridPhysicalCompression (side : ProductTileSide) (hL : 2 ≤ L) (hk : k < K)
    (F : ℕ → M.EntryKernel) (u : ℤ × ChildOffset L) (r : M.IncidenceRow) :=
  let D := gridChildMask hL hk u.1 u.2
  D * M.gridPhysicalGram side hL K F k u.1 r * D

theorem gridPhysicalGram_pos (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (F : ℕ → M.EntryKernel) (k : ℕ) (j : ℤ) (r : M.IncidenceRow) :
    (M.gridPhysicalGram side hL K F k j r).PosSemidef :=
  physicalGram_pos _ _ _ _ _

theorem gridPhysicalCompression_pos (side : ProductTileSide) (hL : 2 ≤ L) (hk : k < K)
    (F : ℕ → M.EntryKernel) (u : ℤ × ChildOffset L) (r : M.IncidenceRow) :
    (M.gridPhysicalCompression side hL hk F u r).PosSemidef :=
  compression_pos _ _ (M.gridPhysicalGram_pos side hL K F k u.1 r)

theorem gridPhysicalGram_norm (hb : M.GramGridEstimates side hL K F σ V C E)
    (hk : k ≤ K) (j : ℤ) (r : M.IncidenceRow) :
    let P := M.gridObservations side hL K k j
    Summable (fun y => historyWeight P (k+1) r y • conditionalGram P y
      (columnData (F k) (parentColumn L K k j))) ∧
      ‖M.gridPhysicalGram side hL K F k j r‖ ≤ C*σ^2 := by
  refine physicalGram_norm _ _ _ _ (fun m => ?_) _
  simpa only [gramLag_current] using hb.norm k hk 0 j m

theorem gridPhysicalCompression_norm (hb : M.GramGridEstimates side hL K F σ V C E)
    (hk : k < K) (u : ℤ × ChildOffset L) (r : M.IncidenceRow) :
    ‖M.gridPhysicalCompression side hL hk F u r‖ ≤ L * (C*σ^2) :=
  (compression_norm (columnInclusion (childColumn_subset hL hk u.1 u.2))
    (Nat.cast_nonneg L) _).trans (mul_le_mul_of_nonneg_left
      (M.gridPhysicalGram_norm hb hk.le u.1 r).2 (Nat.cast_nonneg _))

theorem gridPhysicalGram_square (hb : M.GramGridEstimates side hL K F σ V C E)
    (hk : k ≤ K) :
    let g := physicalSquare (M.gridPhysicalGram side hL K F k) (scale L K k)
    Summable g ∧ (∑' z, g z) ≤ C*σ^2*V := by
  let P := M.gridObservations side hL K k
  let f := fun j (y : Fin (k+1) → M.IncidenceRow) =>
    conditionalGram (P j) y (columnData (F k) (parentColumn L K k j))
  have he : M.gridLagCost side hL K F 0 k =
      fun z => historySquare (P z.1) (scale L K k) (f z.1) z.2 := by
    funext z
    rw [gridLagCost,gramLagSquare,gramLag_current]
    rfl
  obtain ⟨hs,hu⟩ := hb.lag k hk 0
  rw [he] at hs hu
  have ht : 0 < (scale L K k:ℝ) := by exact_mod_cast truncationScale_pos hL K k
  obtain ⟨hs',hb'⟩ := physicalSquare_mean P f ht hs
  exact ⟨hs',hb'.trans hu⟩

theorem gridPhysicalCompression_square (hb : M.GramGridEstimates side hL K F σ V C E)
    (hk : k < K) :
    let g := physicalSquare (M.gridPhysicalCompression side hL hk F) (scale L K (k+1))
    Summable g ∧ (∑' z, g z) ≤ (L:ℝ)^2 * (C*σ^2*V) := by
  intro g
  have hn : 0 ≤ g := fun _ => mul_nonneg (Nat.cast_nonneg _) (matrixHSsq_nonneg _)
  obtain ⟨hs,hu⟩ := M.gridPhysicalGram_square hb hk.le
  obtain ⟨hs',hu'⟩ := childOffsetCost hs hn (by
    intro j i r
    have hc := compression_HSsq_le (columnInclusion (childColumn_subset hL hk j i))
      (Nat.cast_nonneg L) (M.gridPhysicalGram side hL K F k j r)
    refine (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (scale L K (k+1)))).trans_eq ?_
    dsimp only [physicalSquare]
    rw [scale_succ_mul hk,Nat.cast_mul]
    ring)
  exact ⟨hs',hu'.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {L K k : ℕ} {hL : 2 ≤ L} {F G : ℕ → M.EntryKernel} {σ V C E : ℝ}

abbrev ComparisonRelabel (L : ℕ) := ℕ → (ℤ × ChildOffset L) → M.IncidenceRow ≃ M.IncidenceRow

def comparisonPlus (L : ℕ) (e : M.GridRelabel) : M.ComparisonRelabel L :=
  fun k u => e (k+1) (childColumnIndex u.1 u.2)

def comparisonMinus (L : ℕ) (e : M.GridRelabel) : M.ComparisonRelabel L :=
  fun k u => e k u.1

def mixedEnergyLayer (hL : 2 ≤ L) (K : ℕ) (F G : ℕ → M.EntryKernel)
    (e : M.GridRelabel) (k : ℕ) :=
  mixedTrace (M.gridPhysicalGram .P hL K F k) (M.gridPhysicalGram .S hL K G k) (e k)
    (scale L K k)

def mixedEnergy (hL : 2 ≤ L) (K : ℕ) (F G : ℕ → M.EntryKernel)
    (e : M.GridRelabel) (k : ℕ) :=
  ∑' z, M.mixedEnergyLayer hL K F G e k z

/-- The scale at level `k+1` is the weight `t/L` of each compression. -/
def comparisonLayer (hL : 2 ≤ L) (K : ℕ) (F G : ℕ → M.EntryKernel)
    (φ : M.ComparisonRelabel L) (k : ℕ) (z : (ℤ × ChildOffset L) × M.IncidenceRow) : ℝ :=
  if hk : k < K then mixedTrace (M.gridPhysicalCompression .P hL hk F)
    (M.gridPhysicalCompression .S hL hk G) (φ k) (scale L K (k+1)) z else 0

def mixedComparison (hL : 2 ≤ L) (K : ℕ) (F G : ℕ → M.EntryKernel)
    (φ : M.ComparisonRelabel L) (k : ℕ) :=
  ∑' z, M.comparisonLayer hL K F G φ k z

theorem mixedEnergy_bound (hf : M.GramGridEstimates .P hL K F σ V C E)
    (hg : M.GramGridEstimates .S hL K G σ V C E) (e : M.GridRelabel) (hk : k ≤ K) :
    0 ≤ M.mixedEnergyLayer hL K F G e k ∧ Summable (M.mixedEnergyLayer hL K F G e k) ∧
    M.mixedEnergy hL K F G e k ∈ Set.Icc 0 (2*C*σ^2*V) := by
  obtain ⟨ha,ha'⟩ := M.gridPhysicalGram_square hf hk
  obtain ⟨hb,hb'⟩ := M.gridPhysicalGram_square hg hk
  obtain ⟨hn,hs,hu⟩ := mixedTrace_sum _ _ (e k) _ (Nat.cast_nonneg _)
    (M.gridPhysicalGram_pos .P hL K F k) (M.gridPhysicalGram_pos .S hL K G k) ha hb
  refine ⟨hn,hs,tsum_nonneg hn,(hu.trans (add_le_add ha' hb')).trans_eq ?_⟩
  ring

theorem mixedComparison_bound (hf : M.GramGridEstimates .P hL K F σ V C E)
    (hg : M.GramGridEstimates .S hL K G σ V C E) (φ : M.ComparisonRelabel L) (hk : k < K) :
    0 ≤ M.comparisonLayer hL K F G φ k ∧ Summable (M.comparisonLayer hL K F G φ k) ∧
    M.mixedComparison hL K F G φ k ∈ Set.Icc 0 (2*(L:ℝ)^2*C*σ^2*V) := by
  obtain ⟨ha,ha'⟩ := M.gridPhysicalCompression_square hf hk
  obtain ⟨hb,hb'⟩ := M.gridPhysicalCompression_square hg hk
  obtain ⟨hn,hs,hu⟩ := mixedTrace_sum _ _ (φ k) _ (Nat.cast_nonneg _)
    (M.gridPhysicalCompression_pos .P hL hk F) (M.gridPhysicalCompression_pos .S hL hk G) ha hb
  have he : M.comparisonLayer hL K F G φ k = mixedTrace (M.gridPhysicalCompression .P hL hk F)
      (M.gridPhysicalCompression .S hL hk G) (φ k) (scale L K (k+1)) := by
    funext z
    rw [comparisonLayer,dite_eq_left hk]
  unfold mixedComparison
  rw [he]
  refine ⟨hn,hs,tsum_nonneg hn,(hu.trans (add_le_add ha' hb')).trans_eq ?_⟩
  ring

/-- For every system of counting bijections, the mixed energies and
the comparison terms are absolutely summable in columns and physical rows. -/
theorem mixedEnergyBounds (hf : M.GramGridEstimates .P hL K F σ V C E)
    (hg : M.GramGridEstimates .S hL K G σ V C E) :
    (∀ e : M.GridRelabel, ∀ k ≤ K,
      Summable (M.mixedEnergyLayer hL K F G e k) ∧
      M.mixedEnergy hL K F G e k ∈ Set.Icc 0 (2*C*σ^2*V)) ∧
    (∀ φ : M.ComparisonRelabel L, ∀ k < K,
      Summable (M.comparisonLayer hL K F G φ k) ∧
      M.mixedComparison hL K F G φ k ∈ Set.Icc 0 (2*(L:ℝ)^2*C*σ^2*V)) :=
  ⟨fun e _ hk => (M.mixedEnergy_bound hf hg e hk).2,
    fun φ _ hk => (M.mixedComparison_bound hf hg φ hk).2⟩

variable [M.AxisLaws]

theorem truncateLevels_mixedEnergyBounds :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∃ H : ℝ, 0 < H ∧
    ∀ {D K : ℕ}, scale L K 0 ≤ D →
    ∀ F G : M.EntryKernel, M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
      M.entrySupported (M.matrixBox D) G → (∀ x, ‖G x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ →
    let P := M.gramTileKernel .P hL K F σ
    let S := M.gramTileKernel .S hL K G σ
    let V := M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension
    (∀ e : M.GridRelabel, ∀ k ≤ K,
      Summable (M.mixedEnergyLayer hL K P S e k) ∧
      M.mixedEnergy hL K P S e k ∈ Set.Icc 0 (H*σ^2*V)) ∧
    (∀ φ : M.ComparisonRelabel L, ∀ k < K,
      Summable (M.comparisonLayer hL K P S φ k) ∧
      M.mixedComparison hL K P S φ k ∈ Set.Icc 0 ((L:ℝ)^2*H*σ^2*V)) := by
  obtain ⟨L₀,hL₀,h⟩ := M.truncateLevels_gramEstimates
  refine ⟨L₀,hL₀,?_⟩
  intro L hL hl
  obtain ⟨C,E,hC,_,hu⟩ := h hL hl
  refine ⟨2*C,by positivity,?_⟩
  intro D K hD F G hF hf hG hg σ hσ
  rw [show (L:ℝ)^2*(2*C) = 2*(L:ℝ)^2*C by ring]
  exact M.mixedEnergyBounds (hu .P hD F hF hf hσ) (hu .S hD G hG hg hσ)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- The pair estimate also holds after transfer to the other row space.
The two rows use one common history in the source. The two Grams
are evaluated at the transported rows in the target. -/
theorem posteriorPairSquare :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L →
    ∀ {C E : ℝ}, 0 < C → 0 < E → ∃ H : ℝ, 0 < H ∧
    ∀ (source target : ProductTileSide) {K : ℕ} {F : ℕ → M.EntryKernel} {σ V : ℝ},
    M.GramGridEstimates target hL K F σ V C E →
    ∀ {A : ℝ}, 1 ≤ A → ∀ {e : M.GridRelabel}, M.RowDistanceBound source target L K A e →
    let g := M.rowPairLayer target hL K F (M.gridPosteriorPair source hL K) e
    (∀ k ≤ K, Summable (g k)) ∧
    (∑ k ∈ range (K+1), ∑' z, g k z) ≤ H * (1+Real.log A)^2 * σ^2 * V := by
  obtain ⟨L₀,B,hL₀,hB,h⟩ := M.gridPosteriorPair_weighted
  refine ⟨L₀,hL₀,?_⟩
  intro L hL hl C E hC hE
  obtain ⟨H,hH,hg⟩ := M.weightedRowSquare hL hC hE
  refine ⟨H*B,by positivity,?_⟩
  intro source target K F σ V hb A hA e he
  exact hg target hb hA hB (h hL hl source target K he)

/-- Comparison across rows for the truncation kernels, with uniform
constants for both row spaces and all choices of the column bijections. -/
theorem truncateLevels_posteriorPairSquare_map :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∃ H : ℝ, 0 < H ∧
    ∀ (source target : ProductTileSide) {D K : ℕ}, scale L K 0 ≤ D →
    ∀ (F : M.EntryKernel), M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → ∀ {A : ℝ}, 1 ≤ A → ∀ {e : M.GridRelabel},
    M.RowDistanceBound source target L K A e →
    let g := M.rowPairLayer target hL K (M.gramTileKernel target hL K F σ)
      (M.gridPosteriorPair source hL K) e
    let V := M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension
    (∀ k ≤ K, Summable (g k)) ∧
    (∑ k ∈ range (K+1), ∑' z, g k z) ≤ H * (1+Real.log A)^2 * σ^2 * V := by
  obtain ⟨L₁,hL₁,h₁⟩ := M.truncateLevels_gramEstimates
  obtain ⟨L₂,_,h₂⟩ := M.posteriorPairSquare
  refine ⟨max L₁ L₂,hL₁.trans (le_max_left _ _),?_⟩
  intro L hL hl
  obtain ⟨C,E,hC,hE,hu⟩ := h₁ hL (max_le_iff.mp hl).1
  obtain ⟨H,hH,hb⟩ := h₂ hL (max_le_iff.mp hl).2 hC hE
  refine ⟨H,hH,?_⟩
  intro source target D K hD F hF hmax σ hσ A hA e he
  exact hb source target (hu target hD F hF hmax hσ) hA he

/-- On the original row space use the identity bijection with distortion
one. The estimate is independent of any distance cutoff. -/
theorem truncateLevels_posteriorPairSquare :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∃ H : ℝ, 0 < H ∧
    ∀ (side : ProductTileSide) {D K : ℕ}, scale L K 0 ≤ D →
    ∀ (F : M.EntryKernel), M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ →
    let g := M.rowPairLayer side hL K (M.gramTileKernel side hL K F σ)
      (M.gridPosteriorPair side hL K) (fun _ _ => Equiv.refl _)
    let V := M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension
    (∀ k ≤ K, Summable (g k)) ∧
    (∑ k ∈ range (K+1), ∑' z, g k z) ≤ H * σ^2 * V := by
  obtain ⟨L₀,hL₀,h⟩ := M.truncateLevels_posteriorPairSquare_map
  refine ⟨L₀,hL₀,?_⟩
  intro L hL hl
  obtain ⟨H,hH,hb⟩ := h hL hl
  refine ⟨H,hH,?_⟩
  intro side D K hD F hF hmax σ hσ
  simpa only [Real.log_one,add_zero,one_pow,mul_one] using
    hb side side hD F hF hmax hσ le_rfl (M.rowDistanceBound_refl side L K)

end NilpotentActions.GradedModel
end
