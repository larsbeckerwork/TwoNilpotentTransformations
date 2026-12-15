module

public import Nilpotent.Testing.ThreeBands

/-!
# Matrix bands and translated quartic estimates

Both orders of the two matrices use a common decay exponent and exceptional
set. The companion thresholds can be chosen separately in [σ, 2σ].
The quartic estimates are transported by translating the columns, rows and
observation histories together.
-/

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

private theorem line_bound_enlarge {P C U q L σ z : ℝ}
    (hp : 0 ≤ P) (hc : 0 ≤ C) (hu : 0 ≤ U) (hq : 0 ≤ q)
    (hl : 0 ≤ L) (hs : 0 ≤ σ) (hz : 0 ≤ z) :
    U*(P*(C*q*L*(126*σ)) + z) ≤ U*(P*C*L*126+1)*(q*σ + z) := by
  rw [mul_assoc U (P*C*L*126+1)]
  refine mul_le_mul_of_nonneg_left ?_ hu
  have h : 0 ≤ P*C*L*126*z + q*σ := by positivity
  linarith only [h]

set_option maxHeartbeats 1700000 in
/-- The degree in the horizontal cutoff is fixed at unit enlargement.
Using the kernel at length 2^e t enlarges its support by 2^e and
improves the factor t^(-q) in its pointwise bound. -/
theorem lineKernel_degree (ψ : ℝ → ℝ) {A U : ℝ} (ha : 1 ≤ A) (hu : 0 ≤ U)
    (hp : ∀ x, 0 ≤ ψ x) (hb : ∀ x, ψ x ≤ U) (h1 : ∀ x, |x| ≤ 1 → ψ x = 1)
    (ρ : (M.Index → ℝ) → ℝ) {r : ℝ} (hr : 1 ≤ r) {P W : ℝ≥0}
    (hreg : M.HorizontalRegular ψ ρ r P W)
    {d₀ : ℕ} {c H : ℝ} (hmax : HighMaxEstimate.{u,u} M ψ A ρ d₀ c H) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ (L : ℕ) {D : ℝ}, 0 ≤ D →
      ∃ a ≥ (0:ℝ), ∃ C ≥ (0:ℝ), M.LineKernelBound L D a H c C m := by
  have ha' := zero_le_one.trans ha
  have h0 := h1 0 (by norm_num)
  obtain ⟨b,hb₀,C,hC,m,hm,hker⟩ := M.kernelRadii ψ ha' hp h0 ρ hr hreg d₀ 0
  simp only [pow_zero,one_mul] at hker
  refine ⟨m,hm,?_⟩
  intro L D hd
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt ((D+2)*L) (one_lt_two (α := ℝ))
  let a := b*2^e
  have hA : 0 ≤ a := by unfold a; positivity
  let P₀ := M.windowPackingConstant M.productTileDiameter a
  let U₀ := ((2*A+1)*(2:ℝ)^e*U)^2
  have hp₀ : 0 ≤ P₀ := M.windowPackingConstant_nonneg M.productTileDiameter_nonneg hA
  have hU₀ : 0 ≤ U₀ := sq_nonneg _
  have hC₀ := zero_le_one.trans hC
  refine ⟨a,hA,U₀*(P₀*C*(L:ℝ)^M.homogeneousDimension*126+1),by positivity,?_⟩
  intro Q hQ ℓ hbase hL K N F σ B hσ
  let j := fun k => e+markDepth ℓ K k
  have hj (k : ℕ) : (2:ℝ)^j k = 2^e*scale L K k := enlarged_scale hbase K k e
  have ht (k : ℕ) : 1 ≤ (scale L K k:ℝ) :=
    Nat.one_le_cast.mpr (truncationScale_pos hL K k)
  have hle (k : ℕ) : (scale L K k:ℝ) ≤ (2:ℝ)^e*scale L K k :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
  have hrad (k : ℕ) := hker Q hQ _ ((ht k).trans (hle k))
  have hh : ∀ k ≤ K, ∀ z : M.Point ℤ,
      M.horizontalHigh ψ A ρ d₀ Q ((2:ℝ)^j k) z.coord ≠ 0 →
        M.latticeGauge z ≤ a*scale L K k := by
    intro k _
    rw [hj,show a = b*2^e from rfl,mul_assoc]
    exact M.highKernel_local (hrad k).1 (hrad k).2.1
  obtain ⟨Y,hy⟩ := M.highMovingKernel (M.FactorSlot .P hL K (M.matrixBox N)) hmax hQ L K j hh
  refine ⟨Y,?_⟩
  intro γ c₀ R k hk u ho v hv x hx
  let g := M.sampleMap (x,v)
  let T := (2:ℝ)^e*scale L K k
  let V := M.covarianceOnGroup hL B R k
  let low := M.horizontalLow ψ A ρ d₀ Q T
  let high := Y.op k (M.covarianceField hL K B.data R k) (M.lineSite (v,x))
  have hsupp : ∀ z : M.Point ℤ, low z.coord ≠ 0 → M.latticeGauge z ≤ a*scale L K k := by
    rw [show a = b*2^e from rfl,mul_assoc]
    exact (hrad k).2.1
  have ht' : 0 < (scale L K k:ℝ) := zero_lt_one.trans_le (ht k)
  have hl := M.covarianceLow_bound hL B hσ R hk low hA
    (mul_nonneg hC₀ (by positivity : 0 ≤ (Q:ℝ)^m)) hsupp
    (fun z => ((hrad k).2.2 z).trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _) (hle k) _))) g
  have hdom := M.lineLeHorizontal γ hL B c₀ ψ ha (one_le_pow₀ (by norm_num)) hu hd he.le
    hp hb h1 R hk ho v hv x hx
  have hsplit : horizontalMatrixAverage ψ A T (fun p => V (M.horizontalPoint p.1 p.2 * g)) =
      M.matrixKernelAt low V g + high := by
    dsimp only [V,high]
    rw [M.splitHorizontal hL B ψ ha' (by unfold T; positivity) hp h0 ρ d₀ Q R k g,
      hy k hk,hj]
    change _ = _ + ∑' z : M.Point ℤ, M.horizontalHigh ψ A ρ d₀ Q T z.coord •
      M.covarianceField hL K B.data R k ((M.productTilePoint .P).symm
        (z * M.productTilePoint .P ((M.productTilePoint .P).symm g)))
    rw [Equiv.apply_symm_apply]
    rfl
  change M.oldLineMean γ hL B c₀ R k u v ≤ U₀ •
    horizontalMatrixAverage ψ A T (fun p => V (M.horizontalPoint p.1 p.2 * g)) at hdom
  rw [hsplit] at hdom
  refine (covariance_operator_compare hU₀ (M.oldLineMean_nonneg γ hL B c₀ R k u v)
    hdom).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add hl le_rfl) hU₀).trans ?_
  exact line_bound_enlarge hp₀ hC₀ hU₀ (by positivity) (by positivity) hσ (Real.sqrt_nonneg _)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical NNReal ContDiff
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

set_option maxHeartbeats 1400000 in
/-- Use a fixed smooth cutoff equal to one on the unit interval and the
normalized density from the walk comparison. The maximal estimate
then applies to every band with the same decay exponent. -/
theorem lineKernel_exponents :
    ∃ c > (0:ℝ), ∃ H : ℝ, ∃ m : ℕ, 1 ≤ m ∧ ∀ (L : ℕ) {D : ℝ}, 0 ≤ D →
      ∃ a ≥ (0:ℝ), ∃ C ≥ (0:ℝ), M.LineKernelBound L D a H c C m := by
  let _ := M.finiteIndex
  let ψ : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hd : ContDiff ℝ ∞ (ψ : ℝ → ℝ) := ψ.contDiff
  have hp (x : ℝ) : 0 ≤ ψ x := ψ.nonneg
  have h1 (x : ℝ) (hx : |x| ≤ 1) : ψ x = 1 := by
    apply ψ.one_of_mem_closedBall
    rwa [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
  have h0 := h1 0 (by norm_num)
  have hs (x : ℝ) (hx : 2 < |x|) : ψ x = 0 := by
    apply ψ.zero_of_le_dist
    rw [dist_zero_right,Real.norm_eq_abs]
    exact hx.le
  obtain ⟨hρ,hc,hm,hpρ,_⟩ := M.walkDensity_properties
  obtain ⟨P,hP⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hρ (by simp)
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuous hρ.continuous
  let W := b.toNNReal
  have hW (x) : ‖M.walkDensity x‖ ≤ (W:ℝ) := (hb x).trans (Real.le_coe_toNNReal _)
  have hρ' : ContDiff ℝ 1 M.walkDensity := hρ.of_le (by simp)
  obtain ⟨r,hr,K,hreg⟩ := M.horizontalRegular ψ hd hp h0 (by norm_num : (0:ℝ) ≤ 2) hs
    M.walkDensity P W hρ' hP hpρ hW hm (by norm_num : (1:ℝ) ≤ 2) M.walkDensity_zero
  obtain ⟨d₀,_,c,hc,H,_,_,_,_,_,hmax,_⟩ := fixedInputMax.{u,u} M ψ hd hp h0
    (by norm_num : (0:ℝ) ≤ 2) hs M.walkDensity P W hρ' hP hpρ hW hm
    (by norm_num : (1:ℝ) ≤ 2) M.walkDensity_zero
  refine ⟨c,hc,H,?_⟩
  exact M.lineKernel_degree ψ (by norm_num : (1:ℝ) ≤ 2) zero_le_one hp (fun _ => ψ.le_one) h1
    M.walkDensity hr hreg hmax

/-- The two generator orders use a single β, independent of the
scale ratio L, the offset bound D and the permitted support mass A. -/
theorem rawTestVariation_uniform :
    ∃ β > (0:ℝ), β ≤ 1/2 ∧ ∀ L : ℕ, ∀ {D A : ℝ}, 0 ≤ D → 0 ≤ A →
      (∃ C ≥ (0:ℝ), M.RawTestVariation L D A β C) ∧
      (∃ C ≥ (0:ℝ), M.swapAxes.RawTestVariation L D A β C) := by
  obtain ⟨c,hc,H,m,hm,h⟩ := M.lineKernel_exponents
  obtain ⟨u,hu,F,n,hn,g⟩ := M.swapAxes.lineKernel_exponents
  obtain ⟨q,hq,hq₁,hq₂,z,_,hz₁,hz₂,hβ,hβ'⟩ := commonMask_exponents hc hu m n
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  have hmul (j : ℕ) (hj : j ≤ q) : z/q*j ≤ z := by
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hβ.le).trans_eq ?_
    exact div_mul_cancel₀ _ hq'.ne'
  refine ⟨z/q,hβ,hβ',?_⟩
  intro L D A hD hA
  obtain ⟨a,ha,C,hC,hker⟩ := h L hD
  obtain ⟨b,hb,U,hU,gker⟩ := g L hD
  exact ⟨M.rawTestVariation_of_kernel ha hC hm hA hβ hβ' ((hmul m hq₁).trans hz₁) hker,
    M.swapAxes.rawTestVariation_of_kernel hb hU hn hA hβ hβ' ((hmul n hq₂).trans hz₂) gker⟩

/-- The group fixes β first. For each pair of factor families
the exceptional set is then chosen before every test and every grid. -/
theorem jointMask_lines_uniform :
    ∃ β > (0:ℝ), β ≤ 1/2 ∧ ∀ L : ℕ, ∀ {D A : ℝ}, 0 ≤ D → 0 ≤ A →
      ∃ C ≥ (0:ℝ), ∃ C' ≥ (0:ℝ),
      ∀ {ℓ : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L} {K N : ℕ}
        {F : M.EntryKernel} {G : M.swapAxes.EntryKernel}
        (P : ∀ n, M.BandFactorization .P hL K N F (maskBand n))
        (S : ∀ n, M.swapAxes.BandFactorization .P hL K N G (maskBand n))
        {J : ℝ}, 1 ≤ J → ∀ Q : Finset M.MatrixEntry, (Q.card:ℝ) ≤ A*M.bandVolume N →
      ∃ E ⊆ Q, (E.card:ℝ) ≤ M.jointMaskCost L D*(1-maskRatio β)⁻¹*M.bandVolume N/J ∧
      ∀ H : ℕ → M.TestEntry, (∀ k x r, (r,x) ∉ Q → H k x r = 0) →
        (∀ x r, (∑ j ∈ range K, M.testDelta H (j+1) x r) ≤ 2*J) →
          M.AllLineBounds hL P D β C J (M.maskTest E H) ∧
          M.swapAxes.AllLineBounds hL S D β C' J (M.exchangeTest ∘ M.maskTest E H) := by
  obtain ⟨β,hβ,hβ',hb⟩ := M.rawTestVariation_uniform
  refine ⟨β,hβ,hβ',?_⟩
  intro L D A hD hA
  obtain ⟨⟨C,hC,hP⟩,⟨C',hC',hS⟩⟩ := hb L hD hA
  refine ⟨C,hC,C',hC',?_⟩
  intro ℓ hbase hL K N F G P S J hJ Q hQ
  obtain ⟨E,he,hc,ha⟩ := M.jointMask hL P S (zero_lt_one.trans_le hJ) hβ D Q
  refine ⟨E,he,hc,?_⟩
  intro H hs hv
  have hb := ha H (fun k x r h => (hs (k+1) x r h).trans (hs k x r h).symm)
  have hv' (x r) : (∑ j ∈ range K, M.testDelta (M.maskTest E H) (j+1) x r) ≤ 2*J := by
    refine le_trans (sum_le_sum fun j _ => ?_) (hv x r)
    rw [testDelta,maskTest_delta,testDelta]
    split <;> simp
  constructor
  · intro n γ V c₀ h
    exact hP hbase (P n) γ _ V c₀ hJ Q hQ (hb n).1 h hv'
  · intro n γ V c₀ h
    refine hS hbase (S n) γ _ V c₀ hJ _ (M.exchangeEntry_card Q hQ) (hb n).2 h ?_
    intro y s
    obtain ⟨⟨r,x⟩,hp⟩ := M.exchangeEntry.surjective (s,y)
    rw [exchangeEntry_apply] at hp
    cases hp
    simp only [exchangeDelta]
    exact hv' x r

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

/-- For p₀ = 2p, the exponent on the frozen mass is 1 − 2/p₀.
The same estimate applies to both testing kernels when the approximation
changes. A bounds the kernel only on the incidence chart. -/
theorem affectedTrace_uniform :
    ∃ p : ℕ, 4 ≤ p ∧ ∀ {L : ℕ} (hL : 2 ≤ L) {P : ℕ}, 1 ≤ P →
    ∃ D ≥ (0:ℝ), ∀ (γ : ℤ × ℤ) {K N : ℕ}
      {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ),
      0 ≤ σ → ∀ (c₀ : ℕ → M.OriginChartIndex → ℤ) (k : ℕ), k ≤ K →
      ∀ (b : M.OriginChartIndex) (z : ℤ) (G : M.TestEntry) {A : ℝ}, 0 ≤ A →
      let t := scale L K k
      let a := γ.1+b.1.1*t
      let y := γ.2+b.1.2*t
      |a+y+z| ≤ (P:ℤ)*t → |c₀ k b-z| ≤ (P:ℤ)*t →
      (∀ x ∈ Ico a (a+t), ∀ r ∈ M.sampleWindow t a y b.2, ‖G x r‖ ≤ A) →
      M.leftWindow γ hL B k b G (c₀ k b) true ≤
        D*A^2*σ^(p:ℝ)⁻¹*(M.frozenMass γ hL B c₀ k b)^(1-(p:ℝ)⁻¹) := by
  obtain ⟨p,hp,C,hC,h⟩ := M.testMatrix_schatten
  refine ⟨p,hp,?_⟩
  intro L hL P hP
  have hCap := M.sampleCap_nonneg L P M.rowDimension
  refine ⟨C^2*(M.sampleCap L P M.rowDimension)^(p:ℝ)⁻¹,by positivity,?_⟩
  intro γ K N F σ B hσ c₀ k hk b z G A hA t a y hz hc hG
  have ht : 0 < t := truncationScale_pos hL K k
  have hw := M.sampleWindow_bounds ht hP hz b.2
  have hU := M.sampleU_cap hL K k B.data hk true B.run hσ hw hc
    (Subset.refl (M.sampleRectangle t a y b.2))
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (by omega : 1 < p)
  have he := affectedTrace_normalized _ _ (s := (t:ℝ)^M.rowDimension) hp' (by positivity)
    hCap hσ (h ht a y b.2 G hA hG) hU
  rw [mul_pow,mul_right_comm (C^2)] at he
  exact he

set_option maxHeartbeats 1100000 in
/-- The cell packing constant is A and the two pointwise bounds are R.
For p₀ = 2p the power of σ is −1 + 4/p₀. The empty approximation is
treated separately in approxLeftChange_empty. -/
theorem affectedPowerCost_uniform :
    ∃ p : ℕ, 4 ≤ p ∧ ∀ {L : ℕ} (hL : 2 ≤ L) {P : ℕ}, 1 ≤ P →
    ∃ D ≥ (0:ℝ), ∀ (γ : ℤ × ℤ) {K N : ℕ}
      {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ), 0 < σ →
      ∀ (T : Finset M.CellLabel) {A R : ℝ}, 0 ≤ A → 0 ≤ R → M.ChangePacking T A →
      (∑ q ∈ T, M.cellVolume q) ≤ A*M.bandVolume N →
      ∀ (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
        (c c₀ : ℕ → M.OriginChartIndex → ℤ),
      (∀ i ∈ M.windowIndices K V, M.WindowOffsets γ L K P c c₀ i) →
      (∀ i ∈ M.windowIndices K V, ¬ M.affected γ L K T i →
        M.chartHolds γ L K i (fun x r => C i.1 x r = C (i.1+1) x r)) →
      (∀ i ∈ M.windowIndices K V, M.affected γ L K T i →
        M.chartHolds γ L K i (fun x r => ‖M.middleTest H C i.1 x r‖ ≤ R ∧
          ‖M.currentTest H C i.1 x r‖ ≤ R)) →
      M.approxLeftChange γ hL B H C V c₀ ≤
        D*A*R^2*M.bandVolume N*σ^(-1+2*(p:ℝ)⁻¹) := by
  obtain ⟨p,hp,h⟩ := M.affectedTrace_uniform
  refine ⟨p,hp,?_⟩
  intro L hL P hP
  obtain ⟨D,hD,ht⟩ := h hL hP
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (by omega : 1 < p)
  obtain ⟨E,hE,hs⟩ := M.affectedSum hL P (show 0 < (p:ℝ)⁻¹ by positivity)
    (inv_lt_one_of_one_lt₀ hp')
  refine ⟨E*(2*D),by positivity,?_⟩
  intro γ K N F σ B hσ T A R hA hR hT hv H C V c c₀ hoff hagree htest
  rw [M.approxLeftChange_support γ hL B H C V c₀ T hagree]
  let S := (M.windowIndices K V).filter (M.affected γ L K T)
  have hS i (hi : i ∈ S) := And.intro (mem_filter.mp hi).2 (hoff i (mem_filter.mp hi).1)
  refine (hs γ B hσ T hA hT hv c c₀ S hS (M.approxWindowChange γ hL B H C c₀)
    (show 0 ≤ 2*D*R^2 by positivity) ?_).trans_eq (by ring)
  intro i hi
  have h := htest i (mem_filter.mp hi).1 (hS i hi).1
  have ho := (hS i hi).2
  have hi' := ((M.mem_windowIndices K V i).mp (mem_filter.mp hi).1).2.1
  have hf := ht γ B hσ.le c₀ i.1 hi' i.2 (c i.1 i.2)
  have hu := hf (M.middleTest H C i.1) hR ho.1 ho.2 (fun x hx r hr => (h x hx r hr).1)
  have hv' := hf (M.currentTest H C i.1) hR ho.1 ho.2 (fun x hx r hr => (h x hx r hr).2)
  unfold approxWindowChange frozenReading
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ M.leftWindow γ hL B i.1 i.2 (M.middleTest H C i.1)
    (c₀ i.1 i.2) true from div_nonneg (matrixHSsq_nonneg _) (by positivity)),
    abs_of_nonneg (show 0 ≤ M.leftWindow γ hL B i.1 i.2 (M.currentTest H C i.1)
    (c₀ i.1 i.2) true from div_nonneg (matrixHSsq_nonneg _) (by positivity))]
  exact (add_le_add hu hv').trans_eq (by ring)

/-- At fixed β and Schatten order 2p, the gain is min(β/16,1/p).
The constants U, W and Y may depend on the scale ratio and the offsets. -/
def MatrixBandRate (β : ℝ) (p : ℕ) : Prop :=
  ∀ {L : ℕ} (hL : 2 ≤ L) {e P ℓ : ℕ}, 0 < e → 2^e ∣ L → L = 2^ℓ → 1 ≤ P →
    ∀ {A D A₀ C₀ : ℝ}, 0 ≤ A → 0 ≤ C₀ → M.RawTestVariation L D A₀ β C₀ →
    ∃ U W Y : ℝ, 0 ≤ U ∧ 0 ≤ W ∧ 0 ≤ Y ∧
    ∀ (γ : ℤ × ℤ) {K N n : ℕ} {F : M.EntryKernel} {θ J R Z : ℝ}
      (B : M.BandFactorization .P hL K N F (maskBand n)) (H C : ℕ → M.TestEntry)
      (V : ℕ → Finset M.OriginChartIndex) (c c₀ : ℕ → M.OriginChartIndex → ℤ)
      (G : M.EntryKernel) (τ : ℝ) (a₀ : ℕ → M.OriginChartIndex → ℤ),
      1 ≤ J → 0 ≤ θ → 0 ≤ R → 0 ≤ Z →
      M.BandCharts γ hL H C V c c₀ G τ a₀ K N P A (maskBand n) θ →
      M.BandChanges (L := L) γ K N H C V R Z →
      (∀ i ∈ M.windowIndices K V, M.RawWindowBound γ H C L K i R) →
      ∀ Q : Finset M.MatrixEntry, (Q.card:ℝ) ≤ A₀*M.bandVolume N →
      M.ActiveRowBound hL B H D (firstCut J β (maskBand n)) Q →
      (∀ i ∈ M.windowIndices K V, M.LineOffset γ c₀ L K D i) →
      (∀ x r, (∑ j ∈ range K, M.testDelta H (j+1) x r) ≤ 2*J) →
      ∀ e' : ℕ, M.matrixBandCost γ hL H C V c G τ K F (maskBand n) e e' ≤
        (U*θ + Real.sqrt ((2*R*(C₀*J^((3:ℝ)/2)) + Y*Z*R^2)*W) *
          (maskBand n)^(min (β/16) (p:ℝ)⁻¹))*M.bandVolume N

set_option maxHeartbeats 1800000 in
theorem matrixBand_uniform (β : ℝ) (_hβ : 0 < β) :
    ∃ p : ℕ, 4 ≤ p ∧ M.MatrixBandRate β p := by
  obtain ⟨p,hp,hcost⟩ := M.affectedPowerCost_uniform
  refine ⟨p,hp,?_⟩
  intro L hL e P ℓ he h hl hP A D A₀ C₀ hA hc₀ hw
  obtain ⟨R₀,X,W,hr,hx,hw',hb⟩ := M.matrixBandEstimate hL he h hP hA
  obtain ⟨Y,hy,ht⟩ := hcost hL hP
  refine ⟨R₀+Real.sqrt (X*W),W,Y,by positivity,hw',hy,?_⟩
  intro γ K N n F θ J R Z B H C V c c₀ G τ a₀ hj hθ hR hZ hc hh hu Q hq ha ho hv e'
  have hJ : 0 < J := zero_lt_one.trans_le hj
  have hV : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  have hσ := maskBand_pos n
  obtain ⟨T,ht₁,ht₂,ht₃,ht₄⟩ := hh
  have hof (i) (hi : i ∈ M.windowIndices K V) : M.WindowOffsets γ L K P c c₀ i := by
    obtain ⟨hi₁,hi₂,hi₃⟩ := (M.mem_windowIndices K V i).mp hi
    have hj' := hc.left i.1 hi₂ i.2 hi₃
    exact ⟨hj'.1,hj'.2.1⟩
  have h₁ := ht γ B hσ T hZ hR ht₁ ht₂ H C V c c₀ hof ht₃ ht₄
  have h₂ := (M.rawChangeLine γ hL B H C V c c₀ hu).trans
    (mul_le_mul_of_nonneg_left (hw hl B γ H V c₀ hj Q hq ha ho hv) (by positivity))
  have h₂' : M.rawLeftChange γ hL B H C V c c₀ ≤
      2*R*(C₀*J^((3:ℝ)/2))*M.bandVolume N*(maskBand n)^(-1+2*(β/16)) := by
    refine h₂.trans_eq ?_
    rw [show (2:ℝ)*(β/16) = β/8 by ring]
    ring
  refine (hb γ B H C V c c₀ G τ a₀ hσ hθ hc e').trans ?_
  exact matrixBand_scalar hσ (maskBand_le_one n) hx hw' (by positivity) (by positivity)
    hV hθ (min_le_left _ _) (min_le_right _ _) h₂' h₁

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d L K C n : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

def matrixLeftValue (hL : 2 ≤ L) (K : ℕ) (F G : M.EntryKernel) (H T : ℕ → M.TestEntry)
    (V : Finset M.SampleVertical) (γ : Origins) (n : ℕ) (τ : ℝ) (p : Triple) : ℂ :=
  let k := p.1
  let t := scale L K k
  wideForm M.geometry V t (grid γ t p)
    (M.fromEntry (M.tileBand .P hL K F (maskBand n) (k+1)))
    (M.fromTest (H (k+1) - T (k+1)))
    (M.fromEntry (M.gramTileKernel .S hL K G τ k))

def matrixRightValue (hL : 2 ≤ L) (K : ℕ) (F G : M.EntryKernel) (H T : ℕ → M.TestEntry)
    (V : Finset M.SampleVertical) (γ : Origins) (n : ℕ) (τ : ℝ) (p : Triple) : ℂ :=
  let k := p.1
  let t := scale L K k
  wideForm M.geometry V t (grid γ t p)
    (M.fromEntry (M.gramTileKernel .P hL K F τ k))
    (M.fromTest (H (k+1) - T (k+1)))
    (M.fromEntry (M.tileBand .S hL K G (maskBand n) (k+1)))

def BandVertical (hL : 2 ≤ L) (K : ℕ) (F : M.EntryKernel) (V : Finset M.SampleVertical) : Prop :=
  ∀ σ k, k ≤ K+1 → M.EntryVerticalSupport V (M.truncateLevels .P hL K F σ k)

def PlaneMatrixBound (hL : 2 ≤ L) (K C e e' : ℕ) (F G : M.EntryKernel)
    (H T : ℕ → M.TestEntry) (n : ℕ) (τ A : ℝ) : Prop :=
  ∀ {γ : Origins} {q : ℕ → ℤ}, PlaneAllowed γ L K C q →
    ∀ U : ℕ → Finset M.OriginChartIndex,
    M.matrixBandCost (matrixGrid γ) hL H T (M.closedCharts γ q hL K U)
      (M.gridC γ q L K) G τ K F (maskBand n) e e' ≤ A

/-- Each companion threshold is fixed across all levels. Both estimates hold
for every finite set of allowed triples, with a common test approximation. -/
def MatrixPairBound (hL : 2 ≤ L) (K C : ℕ) (F G : M.EntryKernel)
    (H T : ℕ → M.TestEntry) (A : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (τ τ' : ℝ), maskBand n ≤ τ → τ ≤ 2*maskBand n →
    maskBand n ≤ τ' → τ' ≤ 2*maskBand n →
    ∀ V, M.BandVertical hL K F V → ∀ γ R, (∀ p ∈ R, Allowed L K C γ p) →
    (∑ p ∈ R, (‖M.matrixLeftValue hL K F G H T V γ n τ p‖ +
      ‖M.matrixRightValue hL K F G H T V γ n τ' p‖)) ≤ A n

variable {F G : M.EntryKernel} {H T : ℕ → M.TestEntry} {τ τ' X Y : ℝ}

set_option maxHeartbeats 1800000 in
theorem matrix_pair_plane {hL : 2 ≤ L} {V : Finset M.SampleVertical}
    (hV : M.BandVertical hL K F V)
    (hP : M.PlaneMatrixBound hL K C d 1 F G H T n τ X)
    (hS : M.swapAxes.PlaneMatrixBound hL K C 1 d (M.exchangeKernel G) (M.exchangeKernel F)
      (M.exchangeTest ∘ H) (M.exchangeTest ∘ T) n τ' Y)
    {γ : Origins} {q : ℕ → ℤ} (hq : PlaneAllowed γ L K C q)
    (R : Finset Triple) (hk : ∀ p ∈ R, p.1 ≤ K)
    (hr : ∀ p ∈ R, p.2.1+p.2.2.1+p.2.2.2 = q p.1) :
    (∑ p ∈ R, (‖M.matrixLeftValue hL K F G H T V γ n τ p‖ +
      ‖M.matrixRightValue hL K F G H T V γ n τ' p‖)) ≤ X+Y := by
  rw [sum_add_distrib]
  apply add_le_add
  · have hleft : ∃ U, (∑ p ∈ R, ‖M.matrixLeftValue hL K F G H T V γ n τ p‖) ≤
        M.matrixBandCost (matrixGrid γ) hL H T (M.closedCharts γ q hL K U)
          (M.gridC γ q L K) G τ K F (maskBand n) d 1 := by
      refine M.family_matrix_charge γ q hL K H T F G (maskBand n) τ d 1 false R
        (M.matrixLeftValue hL K F G H T V γ n τ) hk hr ?_
      intro p hp
      let k := p.1
      let t := scale L K k
      let g := grid γ t p
      have ht : 0 < t := pow_pos (by omega : 0 < L) _
      have hk' : k+1 ≤ K+1 := Nat.succ_le_succ (hk p hp)
      have hs : M.EntryVerticalSupport V (M.tileBand .P hL K F (maskBand n) (k+1)) := by
        intro x z u hu
        rw [tileBand,Pi.sub_apply,hV _ _ hk' x z u hu,hV _ _ hk' x z u hu,sub_zero]
      obtain ⟨W,hw⟩ := M.forward_charts _ (M.gramTileKernel .S hL K G τ k)
        (H (k+1) - T (k+1)) g.1 g.2.1 g.2.2 V ht hs
      exact ⟨W,congrArg norm hw⟩
    obtain ⟨U,hu⟩ := hleft
    exact hu.trans (hP hq U)
  · let a := reverseOrigins γ
    have hright : ∃ U, (∑ p ∈ R, ‖M.matrixRightValue hL K F G H T V γ n τ' p‖) ≤
        M.swapAxes.matrixBandCost (matrixGrid a) hL (M.exchangeTest ∘ H)
          (M.exchangeTest ∘ T) (M.swapAxes.closedCharts a q hL K U)
          (M.swapAxes.gridC a q L K) (M.exchangeKernel F) τ'
          K (M.exchangeKernel G) (maskBand n) 1 d := by
      refine M.swapAxes.family_matrix_charge a q hL K _ _ _ _ _ _ 1 d true R
        (M.matrixRightValue hL K F G H T V γ n τ') hk hr ?_
      intro p hp
      let k := p.1
      let t := scale L K k
      let g := grid γ t p
      have ht : 0 < t := pow_pos (by omega : 0 < L) _
      obtain ⟨W,hw⟩ := M.reverse_charts _ (M.tileBand .S hL K G (maskBand n) (k+1))
        (H (k+1) - T (k+1)) g.1 g.2.1 g.2.2 V ht (hV τ' (k+1) (Nat.succ_le_succ (hk p hp)))
      refine ⟨W,?_⟩
      rw [exchangeTest_sub,M.exchange_truncateLevels] at hw
      simp only [M.exchange_tileBand] at hw
      exact (norm_star _).symm.trans (congrArg norm hw)
    obtain ⟨U,hu⟩ := hright
    exact hu.trans (hS (hq.reverse hL) U)

theorem matrix_pair_sum {hL : 2 ≤ L} (hC : 1 ≤ C) {V : Finset M.SampleVertical}
    (hV : M.BandVertical hL K F V)
    (hP : M.PlaneMatrixBound hL K C d 1 F G H T n τ X)
    (hS : M.swapAxes.PlaneMatrixBound hL K C 1 d (M.exchangeKernel G) (M.exchangeKernel F)
      (M.exchangeTest ∘ H) (M.exchangeTest ∘ T) n τ' Y)
    (γ : Origins) (R : Finset Triple) (hR : ∀ p ∈ R, Allowed L K C γ p) :
    (∑ p ∈ R, (‖M.matrixLeftValue hL K F G H T V γ n τ p‖ +
      ‖M.matrixRightValue hL K F G H T V γ n τ' p‖)) ≤ (2*(C:ℝ)+1)*(X+Y) := by
  obtain ⟨q,f,hq,hf⟩ := familyPartition hL hC γ R hR
  have hm : ∀ p ∈ R, f p ∈ univ := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _ : Fin (2*C+1), (X+Y) := by
      refine sum_le_sum fun i _ => M.matrix_pair_plane hV hP hS (hq i) _
        (fun p hp => (hf p (mem_filter.mp hp).1).1) ?_
      intro p hp
      obtain ⟨hp,hi⟩ := mem_filter.mp hp
      rw [← hi]
      exact (hf p hp).2
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; rfl

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

def matrixBandFactor (raw : Bool) (n : ℕ) (J θ E ω : ℝ) : ℝ :=
  if raw then Real.sqrt J else θ+(J/θ)^matrixDegree E*(maskBand n)^ω

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

set_option maxHeartbeats 1800000 in
theorem matrix_order_uniform {L ℓ C e p : ℕ} (hL : 2 ≤ L) (hl : L = 2^ℓ)
    (he : 0 < e) (hd : 2^e ∣ L)
    {A B E β ω C₀ : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hE : 0 ≤ E)
    (hc₀ : 0 ≤ C₀) (hr : M.RawTestVariation L (planeLine L C) 1 β C₀)
    (hrate : M.MatrixBandRate β p) (hω : ω ≤ min (β/16) (p:ℝ)⁻¹) :
    ∃ U ≥ (0:ℝ),
    ∀ {K N n : ℕ} {J θ τ : ℝ}, 1 ≤ J → 0 < θ → θ ≤ 1 → scale L K 0 ≤ N →
      ∀ {F : M.EntryKernel} (P : M.BandFactorization .P hL K N F (maskBand n))
        (G : M.EntryKernel) (H T : ℕ → M.TestEntry) (Q : Finset M.MatrixEntry),
      M.entrySupported (M.matrixBox N) G → (∀ p, ‖G p‖ ≤ 1) →
      maskBand n ≤ τ → τ ≤ 2*maskBand n →
      (∀ k x r, ‖H k x r‖ ≤ 1) →
      (∀ x r, (∑ j ∈ range K, M.testDelta H (j+1) x r) ≤ 2*J) →
      (Q.card:ℝ) ≤ 1*M.bandVolume N →
      ∀ raw : Bool, (raw = true → θ = 1 ∧ T = 0) →
      (raw = false → M.ActiveRowBound hL P H (planeLine L C) (firstCut J β (maskBand n)) Q) →
      M.ListSummary L ℓ K N H T (A*θ) (B*(J/θ)^E) →
      ∀ e', M.PlaneMatrixBound hL K C e e' F G H T n τ
        (U*M.bandVolume N*matrixBandFactor raw n J θ E ω) := by
  obtain ⟨Z,hz,hz'⟩ := M.family_charts hL hl
  have hP := planeCap_one L C
  have hac := M.companionConstant_nonneg L (planeCap L C)
  obtain ⟨R,hR,hraw⟩ := M.matrixBandRaw_norm hL (mul_nonneg hz ha) he hd hP hac (planeLine L C)
  obtain ⟨X,W,Y,hx,hw,hy,hfine⟩ := hrate hL he hd hl hP hac hc₀ hr
  let U := R+X*Z*A+matrixLoss B C₀ W Y
  have hM := matrixLoss_nonneg hb hc₀ hw hy
  refine ⟨U,by unfold U; positivity,?_⟩
  intro K N n J θ τ hj hθ hθ' hs F P G H T Q hg hg' ht ht' hh hv hQ raw ht0 hactive hsumm e'
    γ q hq V
  have hJ : 0 < J := zero_lt_one.trans_le hj
  have hV : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  have hσ := maskBand_pos n
  let I := M.closedCharts γ q hL K V
  let c := M.gridC γ q L K
  let c₀ := M.parentEnd γ q L K false
  let a₀ := M.parentEnd γ q L K true
  have hc := hz' hq V G H T hs hg hg' hσ.le ht ht' (mul_nonneg ha hθ.le) hsumm.residual
  have ho := M.family_offsets hL hq I
  unfold matrixBandFactor
  split
  next hi =>
    obtain ⟨hz0,hT⟩ := ht0 hi
    rw [hT,hz0,mul_one] at hc
    rw [hT]
    refine (hraw (matrixGrid γ) P H I c c₀ G τ a₀ hσ hj hc hh ho hv e').trans ?_
    rw [mul_right_comm R]
    have he' : R ≤ U := (le_add_of_nonneg_right (by positivity : 0 ≤ X*Z*A)).trans
      (le_add_of_nonneg_right hM)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he' hV) (Real.sqrt_nonneg _)
  next hi =>
    have hB : 0 ≤ B*(J/θ)^E := by positivity
    have hd' := hfine (matrixGrid γ) P H T I c c₀ G τ a₀ hj (mul_nonneg hz (mul_nonneg ha hθ.le))
      hB hB hc (hsumm.changes _ _) (hsumm.raw _ _) Q hQ (hactive (by simpa using hi)) ho hv e'
    refine hd'.trans ?_
    rw [mul_right_comm U]
    apply mul_le_mul_of_nonneg_right _ hV
    rw [mul_add U]
    apply add_le_add
    · rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left hR).trans (le_add_of_nonneg_right hM)) hθ.le
    · have hp' := matrix_power hb hc₀ hw hy hE hj hθ le_rfl hθ'
      have hmm : matrixLoss B C₀ W Y ≤ U := le_add_of_nonneg_left (by positivity)
      rw [← mul_assoc U]
      exact mul_le_mul (hp'.trans (mul_le_mul_of_nonneg_right hmm (by positivity)))
        (Real.rpow_le_rpow_of_exponent_ge hσ (maskBand_le_one n) hω) (by positivity)
        (by unfold U; positivity)

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

set_option maxHeartbeats 2000000 in
/-- Both matrix orders use the same test and the same list. In the unapproximated
case the bound holds without a condition on active rows. -/
theorem matrix_pair_orders {L ℓ C p q : ℕ} (hL : 2 ≤ L) (hl : L = 2^ℓ)
    (hC : 1 ≤ C) (hd : 0 < d) (hdiv : 2^d ∣ L)
    {A B E β ω X Y : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hE : 0 ≤ E)
    (hx : 0 ≤ X) (hr : M.RawTestVariation L (planeLine L C) 1 β X)
    (hy : 0 ≤ Y) (hs : M.swapAxes.RawTestVariation L (planeLine L C) 1 β Y)
    (hp : M.MatrixBandRate β p) (hq : M.swapAxes.MatrixBandRate β q)
    (hω : ω ≤ min (β/16) (p:ℝ)⁻¹) (hω' : ω ≤ min (β/16) (q:ℝ)⁻¹) :
    ∃ U ≥ (0:ℝ), ∀ {K N : ℕ} {J θ : ℝ}, 1 ≤ J → 0 < θ → θ ≤ 1 → scale L K 0 ≤ N →
    ∀ {F G : M.EntryKernel} (P : ∀ n, M.BandFactorization .P hL K N F (maskBand n))
      (S : ∀ n, M.swapAxes.BandFactorization .P hL K N (M.exchangeKernel G) (maskBand n)),
      M.entrySupported (M.matrixBox N) F → (∀ p, ‖F p‖ ≤ 1) →
      M.entrySupported (M.matrixBox N) G → (∀ p, ‖G p‖ ≤ 1) →
      ∀ H T, M.BoxTest K N J H → ∀ raw : Bool, (raw = true → θ = 1 ∧ T = 0) →
      (raw = false → M.JointActiveRows hL P S J β (planeLine L C) (M.matrixBox N) H) →
      M.ListSummary L ℓ K N H T (A*θ) (B*(J/θ)^E) →
      M.swapAxes.ListSummary L ℓ K N (M.exchangeTest ∘ H) (M.exchangeTest ∘ T) (A*θ) (B*(J/θ)^E) →
      M.MatrixPairBound hL K C F G H T
        (fun n => U*M.bandVolume N*matrixBandFactor raw n J θ E ω) := by
  obtain ⟨U,hu,hf⟩ := M.matrix_order_uniform hL hl hd hdiv ha hb hE hx hr hp hω
  have h1 : 2^1 ∣ L := (pow_dvd_pow 2 hd).trans hdiv
  obtain ⟨W,hw,hg⟩ := M.swapAxes.matrix_order_uniform hL hl zero_lt_one h1 ha hb hE hy hs hq hω'
  refine ⟨(2*(C:ℝ)+1)*(U+W),by positivity,?_⟩
  intro K N J θ hj hθ hθ' hn F G P S hF hF' hG hG' H T hh raw h0 hactive hT hT' n τ τ' ht ht'
    hz hz' V hV γ R hR
  have hQ : ((M.matrixBox N).card:ℝ) ≤ 1*M.bandVolume N := by
    rw [one_mul]
    exact M.matrixBox_card_le ((truncationScale_pos hL K 0).trans_le hn)
  have hfirst : M.PlaneMatrixBound hL K C d 1 F G H T n τ
      (U*M.bandVolume N*matrixBandFactor raw n J θ E ω) :=
    hf hj hθ hθ' hn (P n) G H T (M.matrixBox N) hG hG' ht ht' hh.1 hh.2.2 hQ raw h0
    (fun h => (hactive h n).1) hT 1
  have hh' (k x r) : ‖(M.exchangeTest ∘ H) k x r‖ ≤ 1 := by
    simp only [Function.comp_apply,exchangeTest,norm_star]
    exact hh.1 _ _ _
  have hd' (x r) : (∑ j ∈ range K, M.swapAxes.testDelta (M.exchangeTest ∘ H) (j+1) x r) ≤
      2*J := by
    simp only [M.adjointTest_variation]
    exact hh.2.2 _ _
  have h0' (h : raw = true) : θ = 1 ∧ (M.exchangeTest ∘ T) = 0 := by
    refine ⟨(h0 h).1,?_⟩
    rw [(h0 h).2]
    funext k x r
    simp [exchangeTest]
  have hsecond : M.swapAxes.PlaneMatrixBound hL K C 1 d (M.exchangeKernel G) (M.exchangeKernel F)
      (M.exchangeTest ∘ H) (M.exchangeTest ∘ T) n τ'
      (W*M.bandVolume N*matrixBandFactor raw n J θ E ω) :=
    hg hj hθ hθ' hn (S n) (M.exchangeKernel F) _ _ _
    (M.exchangeKernel_box hF) (fun _ => hF' _) hz hz' hh' hd'
    (M.exchangeEntry_card _ hQ) raw h0' (fun h => (hactive h n).2) hT' d
  refine (M.matrix_pair_sum hC hV hfirst hsecond γ R hR).trans_eq ?_
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d L ℓ K N C : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

/-- The finite-sum formulation also bounds the absolutely convergent sum
over the whole set of allowed triples. -/
theorem MatrixPairBound.tsum {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
    {hL : 2 ≤ L} {F G : M.EntryKernel} {H T : ℕ → M.TestEntry} {A : ℕ → ℝ}
    (h : M.MatrixPairBound hL K C F G H T A) (n : ℕ) {τ τ' : ℝ}
    (ht : maskBand n ≤ τ) (ht' : τ ≤ 2*maskBand n) (hs : maskBand n ≤ τ')
    (hs' : τ' ≤ 2*maskBand n) {V : Finset M.SampleVertical}
    (hV : M.BandVertical hL K F V) (γ : Origins) :
    let f : {p // Allowed L K C γ p} → ℝ := fun p =>
      ‖M.matrixLeftValue hL K F G H T V γ n τ p‖ +
      ‖M.matrixRightValue hL K F G H T V γ n τ' p‖
    Summable f ∧ (∑' p, f p) ≤ A n := by
  intro f
  have hn (p) : 0 ≤ f p := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hb (R : Finset {p // Allowed L K C γ p}) : (∑ p ∈ R, f p) ≤ A n := by
    let e : {p // Allowed L K C γ p} ↪ Triple := ⟨Subtype.val,Subtype.val_injective⟩
    have hR : ∀ p ∈ R.map e, Allowed L K C γ p := by
      intro p hp
      obtain ⟨a,_,rfl⟩ := mem_map.mp hp
      exact a.property
    have he := h n τ τ' ht ht' hs hs' V hV γ (R.map e) hR
    rw [sum_map] at he
    exact he
  exact ⟨summable_of_sum_le hn hb,Real.tsum_le_of_sum_le hn hb⟩

/-- The approximation is chosen before any band, companion, origin or family of
triples. The estimate applies to every list satisfying the same budget. -/
def MatrixListEstimate (hL : 2 ≤ L) (ℓ K N C : ℕ) (F G : M.EntryKernel)
    (H : ℕ → M.TestEntry) (J A B E ω U : ℝ) : Prop :=
  ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
    (∃ W : M.ListResult ℓ K N H (A*θ) (B*(J/θ)^E), θ = 1 → W.L = fun _ _ => []) ∧
    ∀ W : M.ListResult ℓ K N H (A*θ) (B*(J/θ)^E),
      M.MatrixPairBound hL K C F G H W.C
        (fun n => U*M.bandVolume N*(θ+(J/θ)^matrixDegree E*(maskBand n)^ω))

/-- The unapproximated test costs at most U V₀ √J without a mask. Fixed tests
satisfy the improved bound with J = 1. For moving tests a common exceptional
set is chosen before the test, independently of both thresholds and the grid. -/
def MatrixBands (hL : 2 ≤ L) (ℓ C : ℕ) (β ω A B E : ℝ) : Prop :=
  ∃ U ≥ (0:ℝ), ∀ {K N : ℕ}, scale L K 0 ≤ N → ∀ F G : M.EntryKernel,
    M.entrySupported (M.matrixBox N) F → (∀ p, ‖F p‖ ≤ 1) →
    M.entrySupported (M.matrixBox N) G → (∀ p, ‖G p‖ ≤ 1) →
    (∃ V, M.BandVertical hL K F V) ∧
    (∀ {J : ℝ}, 1 ≤ J → ∀ H, M.BoxTest K N J H →
      M.MatrixPairBound hL K C F G H 0 (fun _ => U*M.bandVolume N*Real.sqrt J)) ∧
    (∀ H : M.TestEntry, (∀ x r, ‖H x r‖ ≤ 1) → (∀ x r, (r,x) ∉ M.matrixBox N → H x r = 0) →
      M.MatrixListEstimate hL ℓ K N C F G (fun _ => H) 1 A B E ω U) ∧
    (∀ {J : ℝ}, 1 ≤ J → ∃ Q ⊆ M.matrixBox N,
      (Q.card:ℝ) ≤ M.jointMaskCost L (planeLine L C)*(1-maskRatio β)⁻¹*M.bandVolume N/J ∧
      ∀ H, M.BoxTest K N J H →
        M.MatrixListEstimate hL ℓ K N C F G (M.maskTest Q H) J A B E ω U)

variable [M.BracketLaws]

set_option maxHeartbeats 2500000 in
/-- Matrix band estimate (ord:result). The group determines the decay exponent
and the polynomial degree before the scale ratio and offset bound are fixed.
The two band orders are summed together for all allowed triples. -/
theorem matrix_bands :
    ∃ β > (0:ℝ), β ≤ 1/2 ∧ ∃ ω > (0:ℝ),
    ∃ A ≥ (1:ℝ), ∃ B ≥ (1:ℝ), ∃ E ≥ (0:ℝ),
    ∃ ℓ₀ ≥ d, ∀ ℓ ≥ ℓ₀, ∃ hL : 2 ≤ 2^ℓ, ∀ C ≥ 1, M.MatrixBands hL ℓ C β ω A B E := by
  obtain ⟨β,hβ,hβ',hraw⟩ := M.rawTestVariation_uniform
  obtain ⟨p,hp,hf⟩ := M.matrixBand_uniform β hβ
  obtain ⟨q,hq,hg⟩ := M.swapAxes.matrixBand_uniform β hβ
  let ω := min (min (β/16) (p:ℝ)⁻¹) (min (β/16) (q:ℝ)⁻¹)
  have hω : 0 < ω := lt_min (matrixBand_gain hp hβ) (matrixBand_gain hq hβ)
  obtain ⟨A,hA,B,hB,E,hE,hlist⟩ := M.listResult_uniform
  obtain ⟨a,ha,_,_,h₁⟩ := M.validRatios
  obtain ⟨b,hb,_,_,h₂⟩ := M.swapAxes.validRatios
  refine ⟨β,hβ,hβ',ω,hω,A,hA,B,hB,E,hE,max a b,by omega,?_⟩
  intro ℓ hℓ
  obtain ⟨har,hP,_,_⟩ := h₁ ℓ (by omega)
  obtain ⟨_,hS,_,_⟩ := h₂ ℓ (by omega)
  refine ⟨har.large,?_⟩
  intro C hC
  let L := 2^ℓ
  have hl : L = 2^ℓ := rfl
  have hL : 2 ≤ L := har.large
  have hd := (M.positive M.xIndex).trans_le (M.bound M.xIndex)
  obtain ⟨⟨X,hx,hr⟩,⟨Y,hy,hs⟩⟩ := hraw L (planeLine_nonneg L C) zero_le_one
  obtain ⟨U,hu,h⟩ := M.matrix_pair_orders (ω := ω) hL hl hC hd har.divides
    (zero_le_one.trans hA) (zero_le_one.trans hB) hE hx hr hy hs hf hg
    (min_le_left _ _) (min_le_right _ _)
  refine ⟨U,hu,?_⟩
  intro K N hn F G hF hF' hG hG'
  let P := fun n => Classical.choice (hP hL .P hn F hF hF' (maskBand_pos n))
  let S := fun n => Classical.choice (hS hL .P hn (M.exchangeKernel G)
    (M.exchangeKernel_box hG) (fun _ => hG' _) (maskBand_pos n))
  have improved {J : ℝ} (hj : 1 ≤ J) (H : ℕ → M.TestEntry) (hh : M.BoxTest K N J H)
      (hact : M.JointActiveRows hL P S J β (planeLine L C) (M.matrixBox N) H) :
      M.MatrixListEstimate hL ℓ K N C F G H J A B E ω U := by
    intro θ hθ hθ'
    refine ⟨hlist hl hn hj H hh hθ hθ',?_⟩
    intro W
    exact h hj hθ hθ' hn P S hF hF' hG hG' H W.C hh false (by simp) (fun _ => hact)
      (W.summary hl hh.1) (W.reversed hl hh.1)
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨V,_,hv⟩ := M.commonVerticalSupport hL hn
    exact ⟨V,hv .P F hF⟩
  · intro J hj H hh
    obtain ⟨W,hw⟩ := hlist hl hn hj H hh zero_lt_one le_rfl
    have hzero : W.C = 0 := by
      funext j x r
      simp [ListResult.C,listKernel,hw rfl,reportedValue]
    have he := h hj zero_lt_one le_rfl hn P S hF hF' hG hG' H W.C hh true
      (fun _ => ⟨rfl,hzero⟩) (by simp) (W.summary hl hh.1) (W.reversed hl hh.1)
    rw [hzero] at he
    exact he
  · intro H hu' hs'
    exact improved le_rfl _ ⟨fun _ => hu',fun _ => hs',by simp [testDelta]⟩
      (M.jointActiveRows_constant hL P S β (planeLine L C) _ H)
  · intro J hj
    obtain ⟨Q,hQ,hcard,hact⟩ := M.jointMask hL P S (zero_lt_one.trans_le hj)
      hβ (planeLine L C) (M.matrixBox N)
    refine ⟨Q,hQ,hcard,?_⟩
    intro H hh
    exact improved hj _ (hh.mask Q)
      (hact H (fun k x r hn' => (hh.2.1 (k+1) x r hn').trans (hh.2.1 k x r hn').symm))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

/-- The cancellation hypotheses on the physical intervals of the grid of
origin a. At the last level only the pointwise bound is required. -/
structure TranslatedCancellation (L K : ℕ) (a : ℤ) (w : ColumnWeight) : Prop where
  bound : ∀ k ≤ K, ∀ j, ∀ z ∈ shiftedTestColumn L K a k j, ‖w k j z‖ ≤ 1
  mean : ∀ k < K, ∀ j, ∑ z ∈ shiftedTestColumn L K a k j, w k j z = 0
  constant : ∀ k < K, ∀ j, ∃ d : ChildOffset L → ℂ,
    ∀ i, ∀ z ∈ shiftedTestColumn L K a (k+1) (childColumnIndex j i), w k j z = d i

theorem TranslatedCancellation.pullback {L K : ℕ} {a : ℤ} {w : ColumnWeight}
    (h : TranslatedCancellation L K a w) : ColumnCancellation L K (testSign a w) := by
  refine ⟨fun k hk j z hz => h.bound k hk j _ (mem_map.mpr ⟨z,hz,rfl⟩),?_,?_⟩
  · intro k hk j
    simpa only [shiftedTestColumn,sum_map,testSign,Function.comp_apply,Equiv.toEmbedding_apply]
      using h.mean k hk j
  · intro k hk j
    obtain ⟨d,hd⟩ := h.constant k hk j
    exact ⟨d,fun i z hz => hd i _ (mem_map.mpr ⟨z,hz,rfl⟩)⟩

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {X : Type*}

def translatedRankLayer (L K : ℕ) (a : ℤ) (U : ℕ → ℤ → X → Finset M.IncidenceRow)
    (F : ℕ → M.EntryKernel) (k : ℕ) (z : ℤ × X) :=
  (scale L K (k+1):ℝ)^M.homogeneousDimension *
    gramChangeRank (shiftedTestColumn L K a (k+1) z.1) (F (k+1)) (F k) (U (k+1) z.1 z.2)

/-- The row partition may depend on the column and the level. Its row measure
uses the ambient volume t^b. The rank is measured on the current partition. -/
structure TranslatedQuarticInput (side : ProductTileSide) (L K : ℕ) (a : ℤ) (A c σ V : ℝ)
    (U : ℕ → ℤ → X → Finset M.IncidenceRow) (F : ℕ → M.EntryKernel) : Prop where
  summable : ∀ k ≤ K, Summable (fun x => ‖F k x‖^2)
  energy : ∀ k ≤ K, (∑' x, ‖F k x‖^2) ≤ V
  partition : ∀ k ≤ K, ∀ j, M.ObservationPartition side (j*scale L K k+a)
    (scale L K k) A c (U k j)
  op : ∀ k ≤ K, ∀ j i, ‖rowOperator (U k j i) (shiftedTestColumn L K a k j)
    ((scale L K k:ℝ)^M.rowDimension) (F k)‖ ≤ σ
  ranks : ∀ k < K, Summable (M.translatedRankLayer L K a U F k)
  budget : (∑ k ∈ range K, ∑' z, M.translatedRankLayer L K a U F k z) ≤ V/σ^2

theorem translatedRankLayer_eq (side : ProductTileSide) (L K : ℕ) (a : ℤ)
    (U : ℕ → ℤ → X → Finset M.IncidenceRow) (F : ℕ → M.EntryKernel) (k : ℕ) :
    M.gramRankLayer L K (M.testWindowsPreimage side a U) (M.testPullback side a F) k =
      M.translatedRankLayer L K a U F k := by
  funext z
  dsimp only [gramRankLayer,translatedRankLayer,testWindowsPreimage,testPullback,testEntry]
  rw [gramChangeRank_pullback,M.map_testRowPreimage]
  rfl

theorem translatedRowOperator_norm (side : ProductTileSide) (a : ℤ)
    (U : Finset M.IncidenceRow) (J : Finset ℤ) (V : ℝ) (F : M.EntryKernel) :
    ‖rowOperator (M.testRowPreimage side a U) J V (F ∘ M.testEntry side a)‖ ≤
      ‖rowOperator U (J.map (Equiv.addRight a).toEmbedding) V F‖ := by
  rw [testEntry,rowOperator_pullback]
  refine (tileCountingNorm_pullback _ _ _).trans_eq ?_
  change ‖rowOperator ((M.testRowPreimage side a U).map (M.testRow side a).toEmbedding)
    (J.map (Equiv.addRight a).toEmbedding) V F‖ = _
  rw [M.map_testRowPreimage]

variable [M.AxisLaws]

theorem observationDistance_translate (side : ProductTileSide) (a j : ℤ)
    (r s : M.IncidenceRow) :
    M.observationDistance side (j+a) (M.testRow side a r) (M.testRow side a s) =
      M.observationDistance side j r s :=
  M.testEntry_dist side side a (r,j) (s,j)

theorem translatedPartition {side : ProductTileSide} {a j : ℤ} {t A c : ℝ}
    {U : X → Finset M.IncidenceRow}
    (h : M.ObservationPartition side (j+a) t A c U) :
    M.ObservationPartition side j t A c (fun i => M.testRowPreimage side a (U i)) := by
  refine ⟨⟨?_⟩,?_,?_⟩
  · intro r
    simp only [M.mem_testRowPreimage]
    exact h.partition _
  · intro i
    simpa only [testRowPreimage,card_map] using h.volume i
  · intro i r hr s hs
    rw [← M.observationDistance_translate side a]
    exact h.diameter i _ ((M.mem_testRowPreimage _ _ _ _).mp hr)
      _ ((M.mem_testRowPreimage _ _ _ _).mp hs)

theorem translatedQuarticInput_pullback {side : ProductTileSide} {L K : ℕ} {a : ℤ}
    {A c σ V : ℝ} {U : ℕ → ℤ → X → Finset M.IncidenceRow} {F : ℕ → M.EntryKernel}
    (h : M.TranslatedQuarticInput side L K a A c σ V U F) :
    M.QuarticInput side L K A c σ V (M.testWindowsPreimage side a U)
      (M.testPullback side a F) := by
  let e := M.testEntry side a
  refine ⟨⟨fun k hk => e.summable_iff.mpr (h.summable k hk),
    fun k hk j => M.translatedPartition (h.partition k hk j),?_⟩,?_,?_,?_⟩
  · intro k hk j i
    exact (M.translatedRowOperator_norm side a (U k j i) (parentColumn L K k j)
      _ (F k)).trans (h.op k hk j i)
  · intro k hk
    rw [M.translatedRankLayer_eq]
    exact h.ranks k hk
  · intro k hk
    exact (e.tsum_eq (fun z => ‖F k z‖^2)).trans_le (h.energy k hk)
  · simp_rw [M.translatedRankLayer_eq]
    exact h.budget

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {X Y I : Type*} [MeasurableSpace I]

/-- Targets may be measured independently at every column and level. The two
diameters and the distance between the factors are controlled separately. -/
structure TranslatedTargetWindows (L K : ℕ) (a : ℤ) (A c D R : ℝ)
    (μ : ℕ → ℤ → Measure I) (U W : ℕ → ℤ → I → Finset M.IncidenceRow) : Prop where
  size : ∀ k ≤ K, ∀ j, ∀ᵐ i ∂μ k j,
    M.TargetProduct (scale L K k) (j*scale L K k+a) A c D (U k j i) (W k j i)
  measurable : ∀ k ≤ K, ∀ j, ∀ z, MeasurableSet {i | z ∈ U k j i ×ˢ W k j i}
  overlap : ∀ k ≤ K, ∀ j, ∀ z, μ k j {i | z ∈ U k j i ×ˢ W k j i} ≤ ENNReal.ofReal R

def translatedTargetCost (L K : ℕ) (a : ℤ) (F G : ℕ → M.EntryKernel) (w : ColumnWeight)
    (k : ℕ) (j : ℤ) (U W : Finset M.IncidenceRow) :=
  let t := (scale L K k:ℝ)
  let V := t^M.rowDimension
  t^M.homogeneousDimension *
    productHSCost U W (shiftedTestColumn L K a k j) V V (F k) (G k) (w k j)

def translatedQuarticCost (L K : ℕ) (a : ℤ) (F G : ℕ → M.EntryKernel) (w : ColumnWeight)
    (μ : ℕ → ℤ → Measure I) (U W : ℕ → ℤ → I → Finset M.IncidenceRow) :=
  ∑ k ∈ range (K+1), ∑' j, ∫⁻ i,
    ENNReal.ofReal (M.translatedTargetCost L K a F G w k j (U k j i) (W k j i)) ∂μ k j

theorem translatedTargetCost_eq (L K : ℕ) (a : ℤ) (F G : ℕ → M.EntryKernel) (w : ColumnWeight)
    (k : ℕ) (j : ℤ) (U W : Finset M.IncidenceRow) :
    M.translatedTargetCost L K a F G w k j U W =
      M.targetCost L K (M.testPullback .P a F) (M.testPullback .S a G) (testSign a w) k j
        (M.testRowPreimage .P a U) (M.testRowPreimage .S a W) := by
  dsimp only [translatedTargetCost,targetCost,testPullback,testEntry,testSign]
  rw [productHSCost_pullback,M.map_testRowPreimage,M.map_testRowPreimage]
  rfl

theorem translatedQuarticCost_eq (L K : ℕ) (a : ℤ) (F G : ℕ → M.EntryKernel) (w : ColumnWeight)
    (μ : ℕ → ℤ → Measure I) (U W : ℕ → ℤ → I → Finset M.IncidenceRow) :
    M.translatedQuarticCost L K a F G w μ U W =
      M.quarticCost L K (M.testPullback .P a F) (M.testPullback .S a G) (testSign a w)
        μ (M.testWindowsPreimage .P a U) (M.testWindowsPreimage .S a W) := by
  simp only [translatedQuarticCost,M.translatedTargetCost_eq,quarticCost,testWindowsPreimage]

variable [M.AxisLaws]

theorem translatedTargetProduct {A c D t : ℝ} {j a : ℤ} {U W : Finset M.IncidenceRow}
    (h : M.TargetProduct t (j+a) A c D U W) :
    M.TargetProduct t j A c D (M.testRowPreimage .P a U) (M.testRowPreimage .S a W) := by
  refine ⟨by simpa only [testRowPreimage,card_map] using h.first_size,
    by simpa only [testRowPreimage,card_map] using h.second_size,?_,?_,?_⟩
  · intro r hr r' hr'
    rw [← M.observationDistance_translate .P a]
    exact h.first_diam _ ((M.mem_testRowPreimage _ _ _ _).mp hr)
      _ ((M.mem_testRowPreimage _ _ _ _).mp hr')
  · intro r hr r' hr'
    rw [← M.observationDistance_translate .S a]
    exact h.second_diam _ ((M.mem_testRowPreimage _ _ _ _).mp hr)
      _ ((M.mem_testRowPreimage _ _ _ _).mp hr')
  · intro r hr s hs
    rw [rowSeparation,← M.testEntry_dist .P .S a]
    exact h.separation _ ((M.mem_testRowPreimage _ _ _ _).mp hr)
      _ ((M.mem_testRowPreimage _ _ _ _).mp hs)

theorem translatedTargets_pullback {L K : ℕ} {a : ℤ} {A c D R : ℝ} {μ : ℕ → ℤ → Measure I}
    {U W : ℕ → ℤ → I → Finset M.IncidenceRow}
    (h : M.TranslatedTargetWindows L K a A c D R μ U W) :
    M.TargetWindows L K A c D R μ (M.testWindowsPreimage .P a U) (M.testWindowsPreimage .S a W) := by
  have he (k j) (z : M.IncidenceRow × M.IncidenceRow) :
      {i | z ∈ M.testWindowsPreimage .P a U k j i ×ˢ M.testWindowsPreimage .S a W k j i} =
      {i | (M.testRow .P a z.1,M.testRow .S a z.2) ∈ U k j i ×ˢ W k j i} := by
    ext i
    simp only [testWindowsPreimage,Set.mem_ofPred_eq,mem_product,M.mem_testRowPreimage]
  refine ⟨fun k hk j => (h.size k hk j).mono fun i hi => M.translatedTargetProduct hi,?_,?_⟩
  · intro k hk j z
    rw [he]
    exact h.measurable k hk j _
  · intro k hk j z
    rw [he]
    exact h.overlap k hk j _

/-- The quartic estimate for arbitrary kernels on a translated column grid, using dr/t^b
and ds/t^b. All constants precede the grid origin and number of levels. -/
theorem quartic_translated_uniform {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ T b D R : ℝ, 0 < b → 0 ≤ D → 0 < R →
    ∀ {L : ℕ}, 2 ≤ L → L₀ ≤ L → ∃ H : ℝ, 0 < H ∧
    ∀ {K : ℕ} {σ V : ℝ}, 0 < σ → ∀ a : ℤ,
    ∀ {P : ℕ → ℤ → X → Finset M.IncidenceRow} {S : ℕ → ℤ → Y → Finset M.IncidenceRow}
      {F G : ℕ → M.EntryKernel},
    M.TranslatedQuarticInput .P L K a A c σ V P F →
    M.TranslatedQuarticInput .S L K a A c σ V S G →
    ∀ {w : ColumnWeight}, TranslatedCancellation L K a w →
    ∀ {μ : ℕ → ℤ → Measure I} {U W : ℕ → ℤ → I → Finset M.IncidenceRow},
    M.TranslatedTargetWindows L K a T b D R μ U W →
      M.translatedQuarticCost L K a F G w μ U W ≤ ENNReal.ofReal (H*σ^2*V) := by
  obtain ⟨L₀,hL₀,h⟩ := M.quartic_uniform (I := I) (X := X) (Y := Y) hA hc
  refine ⟨L₀,hL₀,?_⟩
  intro T b D R hb hD hR L hL hl
  obtain ⟨H,hH,hu⟩ := h T b D R hb hD hR hL hl
  refine ⟨H,hH,?_⟩
  intro K σ V hσ a P S F G hf hg w hw μ U W ht
  rw [M.translatedQuarticCost_eq]
  exact hu hσ (M.translatedQuarticInput_pullback hf) (M.translatedQuarticInput_pullback hg)
    hw.pullback (M.translatedTargets_pullback ht)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

theorem levelSum_relabel {X : ℕ → Type*} (S : Finset ℕ)
    (f g : ∀ k, X k → ℝ) (e : ∀ k, Equiv.Perm (X k))
    (he : ∀ k z, f k (e k z) = g k z) {B : ℝ}
    (h : (∀ k ∈ S, Summable (g k)) ∧ (∑ k ∈ S, ∑' z, g k z) ≤ B) :
    (∀ k ∈ S, Summable (f k)) ∧ (∑ k ∈ S, ∑' z, f k z) ≤ B := by
  have hg (k) : f k ∘ e k = g k := funext (he k)
  constructor
  · intro k hk
    apply (e k).summable_iff.mp
    rw [hg]
    exact h.1 k hk
  · refine le_trans (le_of_eq (sum_congr rfl ?_)) h.2
    intro k _
    rw [← (e k).tsum_eq]
    exact tsum_congr (he k)

namespace GradedModel
open RowObservation

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- Use the column basis indexed by offsets z in the original grid. The
physical point of this basis vector is z+a. The row is unchanged. -/
def translatedColumns (a : ℤ) (F : M.EntryKernel) : M.EntryKernel :=
  fun p => F (p.1,p.2+a)

def translatedObservations (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
    (a : ℤ) (k : ℕ) (j : ℤ) : ℕ → RowObservation M.IncidenceRow :=
  M.observationSequence side (fun i => observationColumn L K (j*scale L K k) i+a)
    (t := fun l => (scale L K l:ℝ)) (fun l => Nat.one_le_cast.mpr (truncationScale_pos hL K l))

def translatedHistory (side : ProductTileSide) (a : ℤ) (n : ℕ) :
    Equiv.Perm (Fin n → M.IncidenceRow) :=
  Equiv.arrowCongr (Equiv.refl _) (M.testRow side a)

theorem translatedHistory_apply (side : ProductTileSide) (a : ℤ) {n : ℕ}
    (m : Fin n → M.IncidenceRow) :
    M.translatedHistory side a n m = M.testRow side a ∘ m := rfl

variable [M.AxisLaws]

theorem observationChart_translate (side : ProductTileSide) (a c : ℤ) (r : M.IncidenceRow) :
    (M.observationChart side (c+a) (M.testRow side a r)).val =
      (M.observationChart side c r).val * (M.testOrigin a).val := by
  have he := M.chartTranslate side 0 c r
  rw [add_zero] at he
  rw [M.chartTranslate side a c,he,M.testRow_origin,mul_assoc]

theorem observationLaw_translate (side : ProductTileSide) (a c : ℤ)
    {t : ℝ} (ht : 1 ≤ t) (r s : M.IncidenceRow) :
    (M.observationLaw side (c+a) ht).density (M.testRow side a r) (M.testRow side a s) =
      (M.observationLaw side c ht).density r s := by
  have he : M.sliceDifference (M.observationChart side (c+a) (M.testRow side a r))
      (M.observationChart side (c+a) (M.testRow side a s)) =
      M.sliceDifference (M.observationChart side c r) (M.observationChart side c s) := by
    apply Subtype.ext
    dsimp only [sliceDifference]
    rw [M.observationChart_translate,M.observationChart_translate]
    group
  simp only [observationLaw,he]

variable {L : ℕ} (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ) (a : ℤ) (k : ℕ) (j : ℤ)

theorem historyWeight_translate {n : ℕ} (m : Fin n → M.IncidenceRow) (r : M.IncidenceRow) :
    historyWeight (M.translatedObservations side hL K a k j) n (M.testRow side a r)
      (M.testRow side a ∘ m) = historyWeight (M.gridObservations side hL K k j) n r m :=
  prod_congr rfl fun i _ => M.observationLaw_translate side a _
    (Nat.one_le_cast.mpr (truncationScale_pos hL K i)) r (m i)

theorem historyMass_translate {n : ℕ} (m : Fin n → M.IncidenceRow) :
    historyMass (M.translatedObservations side hL K a k j) (M.testRow side a ∘ m) =
      historyMass (M.gridObservations side hL K k j) m := by
  unfold historyMass
  rw [← (M.testRow side a).tsum_eq]
  exact tsum_congr (fun r => M.historyWeight_translate side hL K a k j m r)

theorem posterior_translate {n : ℕ} (m : Fin n → M.IncidenceRow) (r : M.IncidenceRow) :
    posterior (M.translatedObservations side hL K a k j) (M.testRow side a ∘ m)
      (M.testRow side a r) = posterior (M.gridObservations side hL K k j) m r := by
  rw [posterior,posterior,M.historyWeight_translate,M.historyMass_translate]

theorem conditionalGram_translate {n : ℕ} (m : Fin n → M.IncidenceRow)
    (J : Finset ℤ) (F : M.EntryKernel) :
    conditionalGram (M.translatedObservations side hL K a k j) (M.testRow side a ∘ m)
      (columnData (M.translatedColumns a F) J) =
    conditionalGram (M.gridObservations side hL K k j) m (columnData (F ∘ M.testEntry side a) J) := by
  unfold conditionalGram
  rw [← (M.testRow side a).tsum_eq]
  refine tsum_congr fun r => ?_
  rw [M.posterior_translate]
  rfl

theorem gramLag_translate {n : ℕ} (m : Fin (n+1) → M.IncidenceRow)
    (J : Finset ℤ) (F : M.EntryKernel) (h : ℕ) :
    gramLag (M.translatedObservations side hL K a k j) (M.testRow side a ∘ m)
      (columnData (M.translatedColumns a F) J) h =
    gramLag (M.gridObservations side hL K k j) m (columnData (F ∘ M.testEntry side a) J) h := by
  unfold gramLag
  split
  · exact M.conditionalGram_translate side hL K a k j _ J F
  · rfl

theorem physicalGram_translate (J : Finset ℤ) (F : M.EntryKernel) (r : M.IncidenceRow) :
    physicalGram (M.translatedObservations side hL K a k j) J (M.translatedColumns a F) k
      (M.testRow side a r) =
    physicalGram (M.gridObservations side hL K k j) J (F ∘ M.testEntry side a) k r := by
  unfold physicalGram rowLabelMean
  rw [← (M.translatedHistory side a (k+1)).tsum_eq]
  refine tsum_congr fun y => ?_
  simp only [M.translatedHistory_apply,M.historyWeight_translate,M.conditionalGram_translate]

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel
open RowObservation

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {X : Type*}
  {L : ℕ} (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ) (a : ℤ) (F : ℕ → M.EntryKernel)

def translatedChangeCost (k : ℕ) (z : ℤ × (Fin (k+1+1) → M.IncidenceRow)) :=
  (scale L K (k+1):ℝ) * M.gramColumnCost (M.translatedObservations side hL K a (k+1) z.1)
    (parentColumn L K (k+1) z.1) (M.translatedColumns a (F (k+1))) (M.translatedColumns a (F k)) z.2

theorem translatedGramTrace (k : ℕ) (hf : Summable (fun z => ‖F k z‖^2)) :
    HasSum (columnGramCost (M.translatedObservations side hL K a k) k
      (M.translatedColumns a (F k)) (scale L K k)) (∑' z, ‖F k z‖^2) := by
  let e := Equiv.prodCongr (Equiv.refl M.IncidenceRow) (Equiv.addRight a)
  have he : Summable (fun z => ‖M.translatedColumns a (F k) z‖^2) := e.summable_iff.mpr hf
  rw [← e.tsum_eq]
  exact (conditionalGramTrace _ k he (truncationScale_pos hL K k)).2

variable [M.AxisLaws]

theorem translatedChangeCost_eq (k : ℕ) (z : ℤ × (Fin (k+1+1) → M.IncidenceRow)) :
    M.translatedChangeCost side hL K a F k
      (z.1,M.translatedHistory side a (k+1+1) z.2) =
    M.gramChangeCost side hL K (M.testPullback side a F) k z := by
  simp only [translatedChangeCost,gramColumnCost,gramKernelChange,translatedHistory_apply,
    M.historyMass_translate,M.conditionalGram_translate,gramChangeCost,testPullback,parentColumn]

theorem translatedGramEstimates {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L →
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
    ∀ (side : ProductTileSide) {K : ℕ} {σ V : ℝ}, 0 < σ → ∀ a : ℤ,
    ∀ {U : ℕ → ℤ → X → Finset M.IncidenceRow} {F : ℕ → M.EntryKernel},
    M.TranslatedQuarticInput side L K a A c σ V U F →
    M.GramGridEstimates side hL K (M.testPullback side a F) σ V C E := by
  obtain ⟨L₀,hL₀,h⟩ := M.gramGridEstimates (I := X) hA hc
  refine ⟨L₀,hL₀,?_⟩
  intro L hL hl
  obtain ⟨C,E,hC,hE,hb⟩ := h hL hl
  refine ⟨C,E,hC,hE,?_⟩
  intro side K σ V hσ a U F hf
  have hg := M.translatedQuarticInput_pullback hf
  exact hb side K hσ _ _ hg.family hg.ranks hg.energy hg.budget

/-- The Gram bounds on physical rows. The observations use the left endpoints
of the translated ancestor columns. Both kernels in a change use the
same current history. -/
theorem translatedGram_bounds {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L →
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
    ∀ (side : ProductTileSide) {K : ℕ} {σ V : ℝ}, 0 < σ → ∀ a : ℤ,
    ∀ {U : ℕ → ℤ → X → Finset M.IncidenceRow} {F : ℕ → M.EntryKernel},
    M.TranslatedQuarticInput side L K a A c σ V U F →
    (∀ k ≤ K, ∀ j (y : Fin (k+1) → M.IncidenceRow),
      ‖conditionalGram (M.translatedObservations side hL K a k j) y
        (columnData (M.translatedColumns a (F k)) (parentColumn L K k j))‖ ≤ C*σ^2) ∧
    (∀ k ≤ K,
      let f := columnGramCost (M.translatedObservations side hL K a k) k
        (M.translatedColumns a (F k)) (scale L K k)
      Summable f ∧ (∑' z, f z) ≤ V) ∧
    (∀ k ∈ range K, Summable (M.translatedChangeCost side hL K a F k)) ∧
    (∑ k ∈ range K, ∑' z, M.translatedChangeCost side hL K a F k z) ≤ H*V := by
  obtain ⟨L₁,hL₁,h₁⟩ := M.translatedGramEstimates (X := X) hA hc
  obtain ⟨L₂,_,h₂⟩ := M.conditionalGramChange (I := X) hA hc
  refine ⟨max L₁ L₂,hL₁.trans (le_max_left _ _),?_⟩
  intro L hL hl
  obtain ⟨C,E,hC,_,hc₁⟩ := h₁ hL (max_le_iff.mp hl).1
  obtain ⟨H,hH,hc₂⟩ := h₂ hL (max_le_iff.mp hl).2
  refine ⟨C,H,hC,hH,?_⟩
  intro side K σ V hσ a U F hf
  have hg := M.translatedQuarticInput_pullback hf
  refine ⟨?_,?_,?_⟩
  · intro k hk j y
    obtain ⟨x,rfl⟩ := (M.translatedHistory side a (k+1)).surjective y
    rw [M.translatedHistory_apply,M.conditionalGram_translate]
    have h := (hc₁ side hσ a hf).norm k hk 0 j x
    rw [gramLag_current] at h
    exact h
  · intro k hk f
    have he := M.translatedGramTrace side hL K a F k (hf.summable k hk)
    exact ⟨he.summable,he.tsum_eq.trans_le (hf.energy k hk)⟩
  · have hb := hc₂ side K hσ _ _ hg.family hg.ranks hg.budget
    exact levelSum_relabel (range K) (M.translatedChangeCost side hL K a F)
      (M.gramChangeCost side hL K (M.testPullback side a F))
      (fun k => Equiv.prodCongr (Equiv.refl ℤ) (M.translatedHistory side a (k+1+1)))
      (M.translatedChangeCost_eq side hL K a F) ⟨fun k hk => hb.1 k (mem_range.mp hk),hb.2⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {X : Type*} {L : ℕ}

def translatedPhysicalGram (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (a : ℤ) (F : ℕ → M.EntryKernel) (k : ℕ) (j : ℤ) :=
  physicalGram (M.translatedObservations side hL K a k j) (parentColumn L K k j)
    (M.translatedColumns a (F k)) k

def translatedPairLayer (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (a : ℤ) (F : ℕ → M.EntryKernel) (p : M.GridPair) (k : ℕ)
    (z : ℤ × (M.IncidenceRow × M.IncidenceRow)) :=
  let A := M.translatedPhysicalGram side hL K a F k z.1
  (scale L K k:ℝ) * (p k z.1 z.2 * matrixHSsq (A z.2.2 - A z.2.1))

variable [M.AxisLaws]

theorem translatedPhysicalGram_eq (side : ProductTileSide) (hL : 2 ≤ L)
    (K : ℕ) (a : ℤ) (F : ℕ → M.EntryKernel) (k : ℕ) (j : ℤ) (r : M.IncidenceRow) :
    M.translatedPhysicalGram side hL K a F k j (M.testRow side a r) =
    M.gridPhysicalGram side hL K (M.testPullback side a F) k j r :=
  M.physicalGram_translate side hL K a k j _ _ r

theorem translatedPairLayer_eq (side : ProductTileSide) (hL : 2 ≤ L)
    (K : ℕ) (a : ℤ) (F : ℕ → M.EntryKernel) (p : M.GridPair) :
    M.translatedPairLayer side hL K a F p =
    M.rowPairLayer side hL K (M.testPullback side a F) p
      (fun _ _ => (M.testRow side a).symm) := by
  funext k z
  obtain ⟨j,r,s⟩ := z
  obtain ⟨x,rfl⟩ := (M.testRow side a).surjective r
  obtain ⟨y,rfl⟩ := (M.testRow side a).surjective s
  simp only [translatedPairLayer,rowPairLayer,Equiv.symm_apply_apply,M.translatedPhysicalGram_eq]
  rfl

/-- The two marginals use physical counting measure, and the
distance uses the translated endpoint at each level. -/
theorem translatedPair_bounds {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L →
    ∃ H : ℝ, 0 < H ∧
    ∀ (side : ProductTileSide) {K : ℕ} {σ V : ℝ}, 0 < σ → ∀ a : ℤ,
    ∀ {U : ℕ → ℤ → X → Finset M.IncidenceRow} {F : ℕ → M.EntryKernel},
    M.TranslatedQuarticInput side L K a A c σ V U F →
    ∀ {R : ℝ}, 1 ≤ R → ∀ p : M.GridPair, (∀ k ≤ K, ∀ j, PairMarginals (p k j) 1) →
    (∀ k ≤ K, ∀ j z, p k j z ≠ 0 →
      M.observationDistance side (j*scale L K k+a) z.1 z.2 ≤ R * scale L K k) →
    (∀ k ≤ K, Summable (M.translatedPairLayer side hL K a F p k)) ∧
    (∑ k ∈ range (K+1), ∑' z, M.translatedPairLayer side hL K a F p k z) ≤
      H*(1+Real.log R)^2*σ^2*V := by
  obtain ⟨L₀,hL₀,hu⟩ := M.translatedGramEstimates (X := X) hA hc
  refine ⟨L₀,hL₀,?_⟩
  intro L hL hl
  obtain ⟨C,E,hC,hE,hb⟩ := hu hL hl
  obtain ⟨H,hH,h⟩ := M.weightedRowSquare hL hC hE
  refine ⟨H,hH,?_⟩
  intro side K σ V hσ a U F hf R hR p hp hs
  have hm : M.WeightedRowMeasure side L K R 1 p (fun _ _ _ => 1)
      (fun _ _ => (M.testRow side a).symm) := by
    refine ⟨fun k hk j => (hp k hk j).nonneg,?_,fun _ _ _ _ => le_rfl,?_⟩
    · simpa only [one_pow,mul_one] using hp
    · intro k hk j z hz
      rw [← M.observationDistance_translate side a,Equiv.apply_symm_apply,
        Equiv.apply_symm_apply,mul_one]
      exact hs k hk j z hz
  rw [M.translatedPairLayer_eq]
  simpa only [mul_one] using h side (hb side hσ a hf) hR zero_lt_one hm

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {X Y : Type*}
  {L K k : ℕ}

def translatedRowMap (L K : ℕ) (a : ℤ) (h : M.GridShift) : M.GridRelabel :=
  fun k j => M.rowIdentification (j*scale L K k+a) (h k j)

def translatedEnergy (hL : 2 ≤ L) (K : ℕ) (a : ℤ) (F G : ℕ → M.EntryKernel)
    (e : M.GridRelabel) (k : ℕ) :=
  ∑' z, mixedTrace (M.translatedPhysicalGram .P hL K a F k)
    (M.translatedPhysicalGram .S hL K a G k) (e k) (scale L K k) z

def translatedCompression (side : ProductTileSide) (hL : 2 ≤ L) (hk : k < K)
    (a : ℤ) (F : ℕ → M.EntryKernel) (u : ℤ × ChildOffset L) (r : M.IncidenceRow) :=
  let D := gridChildMask hL hk u.1 u.2
  D * M.translatedPhysicalGram side hL K a F k u.1 r * D

def translatedComparison (hL : 2 ≤ L) (K : ℕ) (a : ℤ) (F G : ℕ → M.EntryKernel)
    (φ : M.ComparisonRelabel L) (k : ℕ) :=
  ∑' z : (ℤ × ChildOffset L) × M.IncidenceRow,
    if hk : k < K then mixedTrace (M.translatedCompression .P hL hk a F)
      (M.translatedCompression .S hL hk a G) (φ k) (scale L K (k+1)) z else 0

variable [M.AxisLaws]

theorem rowIdentification_translate (a c : ℤ) (h : M.Slice (0:ℤ)) (r : M.IncidenceRow) :
    M.rowIdentification (c+a) h (M.testRow .P a r) =
      M.testRow .S a (M.rowIdentification c h r) := by
  apply (M.sliceXY (c+a)).injective
  apply Subtype.ext
  have hp := M.observationChart_translate .P a c r
  have hs := M.observationChart_translate .S a c (M.rowIdentification c h r)
  simp only [observationChart] at hp hs
  rw [M.rowIdentification_apply,hp,hs,M.rowIdentification_apply,mul_assoc]

theorem translatedEnergy_eq (hL : 2 ≤ L) (K : ℕ) (a : ℤ)
    (F G : ℕ → M.EntryKernel) (h : M.GridShift) (k : ℕ) :
    M.translatedEnergy hL K a F G (M.translatedRowMap L K a h) k =
    M.mixedEnergy hL K (M.testPullback .P a F) (M.testPullback .S a G) (M.gridRowMap L K h) k := by
  let e := Equiv.prodCongr (Equiv.refl ℤ) (M.testRow .P a)
  unfold translatedEnergy mixedEnergy
  rw [← e.tsum_eq]
  refine tsum_congr fun z => ?_
  have hze : e z = (z.1,M.testRow .P a z.2) := rfl
  rw [hze]
  simp only [mixedEnergyLayer,mixedTrace,
    translatedRowMap,gridRowMap,M.rowIdentification_translate,M.translatedPhysicalGram_eq]

theorem translatedComparison_eq (hL : 2 ≤ L) (K : ℕ) (a : ℤ)
    (F G : ℕ → M.EntryKernel) (φ ψ : M.ComparisonRelabel L)
    (he : ∀ k u r, φ k u (M.testRow .P a r) = M.testRow .S a (ψ k u r)) (k : ℕ) :
    M.translatedComparison hL K a F G φ k =
    M.mixedComparison hL K (M.testPullback .P a F) (M.testPullback .S a G) ψ k := by
  let e := Equiv.prodCongr (Equiv.refl (ℤ × ChildOffset L)) (M.testRow .P a)
  unfold translatedComparison mixedComparison
  rw [← e.tsum_eq]
  refine tsum_congr fun z => ?_
  have hze : e z = (z.1,M.testRow .P a z.2) := rfl
  rw [hze]
  simp only [comparisonLayer,mixedTrace,
    translatedCompression,gridPhysicalCompression,he,M.translatedPhysicalGram_eq]

/-- The mixed pairing bounds on a translated grid. The shift at each column acts on the
left in its translated slice. A common right translation preserves each
of these identifications, including the child identifications. -/
theorem translatedMixed_bounds {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ D : ℝ, 0 ≤ D →
    ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∃ H : ℝ, 0 < H ∧
    ∀ {K : ℕ} {σ V : ℝ}, 0 < σ → ∀ a : ℤ,
    ∀ {U : ℕ → ℤ → X → Finset M.IncidenceRow} {W : ℕ → ℤ → Y → Finset M.IncidenceRow}
      {F G : ℕ → M.EntryKernel},
    M.TranslatedQuarticInput .P L K a A c σ V U F →
    M.TranslatedQuarticInput .S L K a A c σ V W G →
    ∀ {h : M.GridShift}, M.ShiftBound L K D h →
    let e := M.translatedRowMap L K a h
    (∑ k ∈ range K, (|M.translatedEnergy hL K a F G e (k+1) -
      M.translatedComparison hL K a F G (M.comparisonPlus L e) k| +
      |M.translatedComparison hL K a F G (M.comparisonPlus L e) k -
      M.translatedComparison hL K a F G (M.comparisonMinus L e) k|)) ≤ H*σ^2*V := by
  obtain ⟨L₁,hL₁,h₁⟩ := M.quarticInput_estimates (I := X) (J := Y) hA hc
  obtain ⟨L₂,_,h₂⟩ := M.mixedPairingChange_uniform
  refine ⟨max L₁ L₂,hL₁.trans (le_max_left _ _),?_⟩
  intro D hD L hL hl
  obtain ⟨C,E,hC,hE,hb⟩ := h₁ hL (max_le_iff.mp hl).1
  obtain ⟨H,hH,hu⟩ := h₂ D hD hL (max_le_iff.mp hl).2 hC hE
  refine ⟨H,hH,?_⟩
  intro K σ V hσ a U W F G hf hg h hh e
  obtain ⟨hf',hg'⟩ := hb hσ (M.translatedQuarticInput_pullback hf)
    (M.translatedQuarticInput_pullback hg)
  let e₀ := M.gridRowMap L K h
  have he (k j r) : e k j (M.testRow .P a r) = M.testRow .S a (e₀ k j r) :=
    M.rowIdentification_translate a _ _ _
  have hp := M.translatedComparison_eq hL K a F G (M.comparisonPlus L e) (M.comparisonPlus L e₀)
    (fun k u r => he (k+1) (childColumnIndex u.1 u.2) r)
  have hm := M.translatedComparison_eq hL K a F G (M.comparisonMinus L e) (M.comparisonMinus L e₀)
    (fun k u r => he k u.1 r)
  simp_rw [hp,hm]
  unfold e
  simp_rw [M.translatedEnergy_eq]
  exact hu hf' hg' hh

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel
open RowObservation

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {X : Type*}
  {L : ℕ} (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ) (a : ℤ) (F : ℕ → M.EntryKernel)

def translatedLagSquare (h k : ℕ) (z : ℤ × (Fin (k+1) → M.IncidenceRow)) :=
  let P := M.translatedObservations side hL K a k z.1
  historySquare P (scale L K k)
    (lagDifference P (parentColumn L K k z.1) (M.translatedColumns a (F k)) k h) z.2

def translatedChildSquare (h k : ℕ)
    (z : (ℤ × ChildOffset L) × (Fin (k+1+1) → M.IncidenceRow)) :=
  if hk : k < K then
    let Q := M.translatedObservations side hL K a k z.1.1
    let P := M.translatedObservations side hL K a (k+1) (childColumnIndex z.1.1 z.1.2)
    historySquare P (scale L K (k+1))
      (childDifference (childColumn_subset hL hk z.1.1 z.1.2) L P Q
        (M.translatedColumns a (F (k+1))) (M.translatedColumns a (F k)) k h) z.2
  else 0

variable [M.AxisLaws]

theorem translatedLagSquare_eq (h k : ℕ) (z : ℤ × (Fin (k+1) → M.IncidenceRow)) :
    M.translatedLagSquare side hL K a F h k (z.1,M.translatedHistory side a (k+1) z.2) =
      M.lagSquareLayer side hL K (M.testPullback side a F) h k z := by
  simp only [translatedLagSquare,lagSquareLayer,historySquare,lagDifference,translatedHistory_apply,
    M.historyMass_translate,M.gramLag_translate,testPullback]

theorem translatedChildSquare_eq (h k : ℕ)
    (z : (ℤ × ChildOffset L) × (Fin (k+1+1) → M.IncidenceRow)) :
    M.translatedChildSquare side hL K a F h k (z.1,M.translatedHistory side a (k+1+1) z.2) =
      M.childSquareLayer side hL K (M.testPullback side a F) h k z := by
  have ht : takeLabels (Nat.le_succ (k+1)) (M.testRow side a ∘ z.2) =
      M.testRow side a ∘ takeLabels (Nat.le_succ (k+1)) z.2 := rfl
  simp only [translatedChildSquare,childSquareLayer,historySquare,gridChildDifference,childDifference,
    compressedParent,childObservations,translatedHistory_apply,ht,
    M.historyMass_translate,M.gramLag_translate,testPullback]

/-- Each full history uses the scale of its own column.
Child operators are embedded by the same isometry in the translated basis. -/
theorem translatedSquare_bounds {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L →
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
    ∀ (side : ProductTileSide) {K : ℕ} {σ V : ℝ}, 0 < σ → ∀ a : ℤ,
    ∀ {U : ℕ → ℤ → X → Finset M.IncidenceRow} {F : ℕ → M.EntryKernel},
    M.TranslatedQuarticInput side L K a A c σ V U F →
    ∀ h : ℕ,
    ((∀ k ∈ Ico h (K+1), Summable (M.translatedLagSquare side hL K a F h k)) ∧
      (∑ k ∈ Ico h (K+1), ∑' z, M.translatedLagSquare side hL K a F h k z) ≤ C*σ^2*V) ∧
    ((∀ k ∈ Ico h K, Summable (M.translatedChildSquare side hL K a F h k)) ∧
      (∑ k ∈ Ico h K, ∑' z, M.translatedChildSquare side hL K a F h k z) ≤ H*σ^2*V) := by
  obtain ⟨L₀,hL₀,hu⟩ := M.translatedGramEstimates (X := X) hA hc
  refine ⟨L₀,hL₀,?_⟩
  intro L hL hl
  obtain ⟨C,E,hC,hE,hb⟩ := hu hL hl
  refine ⟨2*C+2*L*C*E,C+2*L*C*E,by positivity,by positivity,?_⟩
  intro side K σ V hσ a U F hf h
  have hg := hb side hσ a hf
  constructor
  · exact levelSum_relabel (Ico h (K+1)) (M.translatedLagSquare side hL K a F h)
      (M.lagSquareLayer side hL K (M.testPullback side a F) h)
      (fun k => Equiv.prodCongr (Equiv.refl ℤ) (M.translatedHistory side a (k+1)))
      (M.translatedLagSquare_eq side hL K a F h) (M.lagSquareSum hg h)
  · exact levelSum_relabel (Ico h K) (M.translatedChildSquare side hL K a F h)
      (M.childSquareLayer side hL K (M.testPullback side a F) h)
      (fun k => Equiv.prodCongr (Equiv.refl (ℤ × ChildOffset L))
        (M.translatedHistory side a (k+1+1)))
      (M.translatedChildSquare_eq side hL K a F h) (M.childSquareSum hg h)

end NilpotentActions.GradedModel
end
