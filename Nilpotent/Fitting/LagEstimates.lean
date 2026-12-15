module

public import Nilpotent.Fitting.KernelChanges

/-!
# Lag estimates
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws] {W : Finset M.IncidenceRow}
  {U : Finset ℤ} {α V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {side : ProductTileSide} {Z : M.ChangeLists α} {L N K m₀ : ℕ}

open HistoryScheme

/-- If each child keeps its parent's fit and data, only the terminal
and initial terms of the telescope remain. -/
theorem HistoryScheme.unchanged_spatial_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (S : Y → M.HistoryScheme X α) (T : ∀ z, (S z).Segment)
    (a : Y → ℕ → List α → FrozenFit X V) (K n : ℕ) (hK : ∀ z, (T z).last = K)
    (h : ∀ z k (hk : k < (T z).last) (v : (S z).Record (k+1) n),
      a z k ((S z).assignedList ((S z).lagParent k n ((T z).spaceParent k n hk v))) =
        a z (k+1) ((S z).assignedList v)) :
    (∑ k ∈ range (K+1), frozenTotal S T a k n) ≤ inheritedTotal S T a K n := by
  rw [spatial_telescope,sum_eq_zero,add_zero]
  · exact sub_le_self _ (sum_nonneg fun z _ => (S z).actual_nonneg (a z) 0 n)
  · intro k hk
    apply sub_eq_zero.mpr
    refine sum_congr rfl fun z _ => ?_
    have hz : k < (T z).last := by rw [hK]; exact mem_range.mp hk
    rw [Segment.inherited,dite_eq_left hz,actual]
    exact sum_congr rfl fun v _ => by rw [h z k hz v]

namespace FitGrid

variable (G : FitGrid Z side W U L N K m₀)
    (F : List α → V →L[ℂ] EuclideanSpace ℂ W) {η : List α → ℝ} (hη : ∀ f, 0 ≤ η f)

def gridGain (P : ℕ → M.EntryKernel) (k n : ℕ) :=
  frozenTotal (fun z : U => G.S z.val) (fun z => G.T z.val)
    (fun z => kernelData P F hη z.val) k n

def kernelChange (P : ℕ → M.EntryKernel) (k n : ℕ) :=
  ∑ z ∈ U, ((G.S z).mixed (kernelData P F hη z) k n -
      (G.S z).actual (kernelData P F hη z) (k+1) n)

def rowFit (η : List α → ℝ) (n k : ℕ) (c : ℤ) :=
  (G.S c).listFit (k+1) n F η

theorem rowFit_isColumnFit (hL : 2 ≤ L) (η : List α → ℝ) {k : ℕ}
    (hk : k < K) (n : ℕ) (c : ℤ) (hc : c ∈ G.C k) :
    IsColumnFit (M := M) (W := W) α V side (scale L N (k+1)) (k+1) n m₀ c
      (G.rowFit F η n k c) := by
  have h := G.position k hk c (G.endpoint_mem hL hk hc)
  exact ⟨G.S c,fun w => F ((G.S c).assignedList w),fun w => η ((G.S c).assignedList w),
    h.rows,h.first,h.current,G.endpoint k hk c hc,h.depth,rfl⟩

theorem kernelChange_abs (P : ℕ → M.EntryKernel) {k : ℕ} (hk : k < K) (n : ℕ) :
    |G.kernelChange F hη P k n| ≤
      ∑ c ∈ G.C k,
        |fitMatrixEnergy (G.rowFit F η n k c) (entryMatrix W (testColumn c (scale L N (k+1))) (P (k+1))) -
         fitMatrixEnergy (G.rowFit F η n k c) (entryMatrix W (testColumn c (scale L N (k+1))) (P (k+2)))| := by
  rw [kernelChange,G.sum_columns hk]
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun c hc => congrArg abs ?_)
  let J := testColumn c (scale L N (k+1))
  have h := (G.S c).mixed_sub_actual k n J (fun z => kernelData P F hη z.val)
    F η (P (k+1)) (P (k+2)) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun z f => by ext x; simp [kernelData,listColumn,entryMatrix])
    (fun z f => by ext x; simp [kernelData,listColumn,entryMatrix])
  rw [← sum_sub_distrib] at h
  refine Eq.trans ?_ h
  rw [sum_subtype (testColumn c (scale L N (k+1))) (fun _ => Iff.rfl)]
  refine sum_congr rfl fun z _ => ?_
  have he := G.same k hk c hc z.val z.property
  exact congrArg₂ (· - ·)
    (he.energy_sum n (replaceData (kernelData P F hη z.val) k))
    (he.energy_sum n (kernelData P F hη z.val (k+1)))

theorem gridGain_bound (P : ℕ → M.EntryKernel) (n : ℕ) {V₀ : ℝ}
    (hterm : (∑ z : U, ‖listColumn (P (K+1)) W z.val‖^2) ≤ V₀) :
    (∑ k ∈ range (K+1), G.gridGain F hη P k n) ≤ V₀ +
      (∑ k ∈ range K, G.inheritedChange P F hη k n) +
      ∑ k ∈ range K, |G.kernelChange F hη P k n| := by
  refine (spatial_telescope_bound (fun z : U => G.S z.val) (fun z => G.T z.val)
    (fun z => kernelData P F hη z.val) K n (fun z => G.last _ z.property)
    (fun z => listColumn (P (K+1)) W z.val) (fun _ _ => rfl) hterm).trans_eq ?_
  simp only [inheritedTotal,mixedTotal,actualTotal,inheritedChange,kernelChange,
    ← sum_sub_distrib,sum_subtype U (fun _ => Iff.rfl)]

end FitGrid

variable (M) [M.AxisLaws]

set_option maxHeartbeats 2400000 in
/-- Both constants are fixed before
the lists, frequencies and penalties. The first term pays for the
terminal energy and kernel update, the second for changes of list. -/
theorem fit_fixed_lag (m₀ : ℕ) {L : ℕ} (hL : 2 ≤ L)
    (hRatio : 2 < (L:ℝ)^((d:ℝ)⁻¹)) {ε : ℝ} (hε : 0 < ε) (he : ε < 1) :
    ∃ C ≥ (0:ℝ), ∃ H ≥ (0:ℝ), ∀ {α V : Type*} [NormedAddCommGroup V]
      [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {D N K : ℕ}
      {Z : M.ChangeLists α} {side : ProductTileSide} {W : Finset M.IncidenceRow} {U : Finset ℤ}
      (G : FitGrid Z side W U L N K m₀) {P₀ : ℝ}, K ≤ N → scale L N 0 ≤ D →
      M.ChangeBudget Z.marks P₀ D → ∀ A : M.EntryKernel, M.entrySupported (M.matrixBox D) A →
      (∀ p, ‖A p‖ ≤ 1) → ∀ {σ : ℝ}, 0 < σ → ∀ (F : List α → V →L[ℂ] EuclideanSpace ℂ W)
      {η : List α → ℝ} (hη : ∀ f, 0 ≤ η f) (n : ℕ) {p R : ℝ},
      0 ≤ p → 0 ≤ R → (Module.finrank ℂ V:ℝ) ≤ p*R →
      let P := M.truncateLevels side hL N A σ
      (∑ k ∈ range (K+1), G.gridGain F hη P k n) ≤
        (D:ℝ)^M.homogeneousDimension *
          (C + H * ((P₀+1)*p^ε) * R^ε *
            (2:ℝ)^(((M.rowDimension*d:ℕ):ℝ)*ε*((n:ℝ)-m₀)) * σ^(2*ε)) := by
  obtain ⟨_,_,C,hC,hkernel⟩ := M.fit_kernel_change m₀ hL
  obtain ⟨H,hH,hlist⟩ := M.fit_list_change m₀ hL hRatio hε he
  let B := M.matrixBallConstant M.productTileRadius
  have hB : 0 ≤ B := M.matrixBallConstant_nonneg M.productTileRadius_nonneg
  refine ⟨(1+C)*B,by positivity,H,hH,?_⟩
  intro α V _ _ _ D N K Z side W U G P₀ hK hD hP A hs ha σ hσ F η hη n p R hp hR hdim P
  let V₀ := B*(D:ℝ)^M.homogeneousDimension
  have ht : (∑ z : U, ‖listColumn (P (K+1)) W z.val‖^2) ≤ V₀ :=
    M.terminal_truncation_bound side hL hD A hs ha hσ (K+1) (by omega) W U _ (fun _ _ => rfl)
  have hc : (∑ k ∈ range K, |G.kernelChange F hη P k n|) ≤ C*V₀ := by
    have h := hkernel (α := α) (V := V) hK hD A hs ha hσ side W n G.C (G.rowFit F η n)
      G.disjoint (fun k hk c hc => G.rowFit_isColumnFit F hL η hk n c hc)
    exact (sum_le_sum fun k hk => G.kernelChange_abs F hη P (mem_range.mp hk) n).trans
      (h.1.trans h.2)
  have hl := hlist G hK hD hP A hs ha hσ F hη n
  refine (G.gridGain_bound F hη P n ht).trans
    ((add_le_add (add_le_add le_rfl hl) hc).trans ?_)
  have hP₀ := hP.nonneg
  have hd := Real.rpow_le_rpow (Nat.cast_nonneg _) hdim hε.le
  rw [Real.mul_rpow hp hR] at hd
  unfold traceScale traceLag
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd (by positivity)) (by positivity)) (by positivity))
    (by positivity))) le_rfl).trans_eq ?_
  unfold V₀
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace ComplexConjugate
namespace NilpotentActions

/-- The midpoint of two unit phases can realize any point in the disk.
The same scale B can therefore be used for every row of every list. -/
theorem fit_phase_pair {B : ℝ} (hB : 0 < B) {z : ℂ} (hz : ‖z‖ ≤ B) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ (B:ℂ) * (u+v) = 2*z := by
  obtain ⟨a,ha,he⟩ : ∃ a : ℂ, ‖a‖ = 1 ∧ (‖z‖:ℂ) * a = z := by
    by_cases h : z = 0
    · exact ⟨1,norm_one,by simp [h]⟩
    have h₀ := norm_ne_zero_iff.mpr h
    refine ⟨z/(‖z‖:ℂ),?_,?_⟩
    · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self h₀]
    · exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr h₀)
  let r := ‖z‖/B
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_one hB).mpr hz
  let t := Real.sqrt (1-r^2)
  have ht : t^2 = 1-r^2 := Real.sq_sqrt (by nlinarith)
  let q : ℂ := ⟨r,t⟩
  have hq : ‖q‖ = 1 := by
    rw [Complex.norm_def,show Complex.normSq q = r*r+t*t from rfl,
      show r*r+t*t = 1 by nlinarith,Real.sqrt_one]
  refine ⟨q*a,conj q*a,by rw [norm_mul,hq,ha,mul_one],
    by rw [norm_mul,Complex.norm_conj,hq,ha,mul_one],?_⟩
  have hu : B * (2*r) = 2*‖z‖ := by unfold r; field_simp
  rw [← add_mul,Complex.add_conj,← mul_assoc]
  change (B:ℂ) * ((2*r:ℝ):ℂ) * a = 2*z
  rw [← Complex.ofReal_mul,hu,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_assoc,he]

variable {X Ω Ψ V : Type*} [Fintype X] [Fintype Ω] [Fintype Ψ]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem fitEnergy_data_mul (w : X → ℝ) (F : V →L[ℂ] EuclideanSpace ℂ X)
    (η B : ℝ) (a : EuclideanSpace ℂ X) :
    fitEnergy w F η ((B:ℂ) • a) = B^2 * fitEnergy w F η a := by
  simp only [fitEnergy,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem fitEnergy_parallelogram (w : X → ℝ) (F : V →L[ℂ] EuclideanSpace ℂ X)
    (η : ℝ) (a b : EuclideanSpace ℂ X) :
    fitEnergy w F η (a+b) + fitEnergy w F η (a-b) =
      2*(fitEnergy w F η a + fitEnergy w F η b) := by
  simp only [fitEnergy,map_add,map_sub,inner_add_left,inner_sub_left,inner_add_right,
    inner_sub_right,Complex.add_re,Complex.sub_re]
  ring

variable {E : HistoryExperiment X Ω} {D : HistoryExperiment X Ψ} {p : Ψ → Ω}

theorem historyGain_data_mul (E : HistoryExperiment X Ω) (D : HistoryExperiment X Ψ)
    (p : Ψ → Ω) (w : Ω) (F : V →L[ℂ] EuclideanSpace ℂ X)
    (η B : ℝ) (a : EuclideanSpace ℂ X) :
    historyGain E D p w F η ((B:ℂ) • a) = B^2 * historyGain E D p w F η a := by
  simp only [historyGain,historyEnergy,fitEnergy_data_mul,mul_sub,mul_sum]

theorem historyGain_parallelogram (E : HistoryExperiment X Ω) (D : HistoryExperiment X Ψ)
    (p : Ψ → Ω) (w : Ω) (F : V →L[ℂ] EuclideanSpace ℂ X)
    (η : ℝ) (a b : EuclideanSpace ℂ X) :
    historyGain E D p w F η (a+b) + historyGain E D p w F η (a-b) =
      2*(historyGain E D p w F η a + historyGain E D p w F η b) := by
  unfold historyGain historyEnergy
  rw [sub_add_sub_comm,← sum_add_distrib]
  simp only [fitEnergy_parallelogram,← mul_sum,sum_add_distrib]
  ring

def phaseDesign (u : X → ℂ) (F : V →L[ℂ] EuclideanSpace ℂ X) :=
  rowModulation (fun x => star (u x)) ∘L F

theorem historyGain_phase (E : HistoryExperiment X Ω) (D : HistoryExperiment X Ψ)
    (p : Ψ → Ω) (w : Ω) (F : V →L[ℂ] EuclideanSpace ℂ X)
    {η : ℝ} (hη : 0 ≤ η) (a : EuclideanSpace ℂ X) (u : X → ℂ) (hu : ∀ x, ‖u x‖ = 1) :
    historyGain E D p w F η (rowModulation u a) =
      historyGain E D p w (phaseDesign u F) η a := by
  simp only [historyGain,historyEnergy,phaseDesign,
    fitEnergy_modulated _ (D.density_nonneg _) u hu F hη,
    fitEnergy_modulated _ (E.density_nonneg _) u hu F hη]

theorem historyGain_multiplier (hp : HistoryRefines E D p) (w : Ω)
    (F : V →L[ℂ] EuclideanSpace ℂ X) {η : ℝ} (hη : 0 ≤ η)
    (a : EuclideanSpace ℂ X) (f u v : X → ℂ) (B : ℝ)
    (hu : ∀ x, ‖u x‖ = 1) (hv : ∀ x, ‖v x‖ = 1)
    (he : ∀ x, (B:ℂ) * (u x + v x) = 2*f x) :
    historyGain E D p w F η (rowModulation f a) ≤
      (B^2/2)*(historyGain E D p w (phaseDesign u F) η a +
        historyGain E D p w (phaseDesign v F) η a) := by
  let x := rowModulation u a
  let y := rowModulation v a
  have hxy : (B:ℂ) • (x+y) = ((2:ℝ):ℂ) • rowModulation f a := by
    ext i
    change (B:ℂ)*(u i*a i+v i*a i) = ((2:ℝ):ℂ)*(f i*a i)
    rw [← add_mul,← mul_assoc,he,Complex.ofReal_ofNat,mul_assoc]
  have hh := congrArg (historyGain E D p w F η) hxy
  rw [historyGain_data_mul,historyGain_data_mul] at hh
  have ht := historyGain_parallelogram E D p w F η x y
  have hn := history_gain_nonneg hp w F hη (x-y)
  rw [← historyGain_phase E D p w F hη a u hu,← historyGain_phase E D p w F hη a v hv]
  change _ ≤ B^2/2 * (historyGain E D p w F η x + historyGain E D p w F η y)
  linarith only [hh,mul_le_mul_of_nonneg_left
    (show historyGain E D p w F η (x+y) ≤
      2*(historyGain E D p w F η x + historyGain E D p w F η y) by
        rw [← ht]; exact le_add_of_nonneg_right hn) (sq_nonneg B)]

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws] {W : Finset M.IncidenceRow}
  {U : Finset ℤ} {α V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {side : ProductTileSide} {Z : M.ChangeLists α} {L N K m₀ : ℕ}

open HistoryScheme

def rawData (P : ℕ → M.EntryKernel) (F : List α → V →L[ℂ] EuclideanSpace ℂ W)
    {η : List α → ℝ} (hη : ∀ l, 0 ≤ η l) (f : List α → W → ℂ)
    (z : ℤ) (k : ℕ) (l : List α) : FrozenFit W V :=
  ⟨F l,η l,hη l,rowModulation (fun x => star (f l x)) (listColumn (P (k+1)) W z)⟩

namespace FitGrid

variable (G : FitGrid Z side W U L N K m₀)
    (F : List α → V →L[ℂ] EuclideanSpace ℂ W) {η : List α → ℝ} (hη : ∀ l, 0 ≤ η l)

def rawGain (f : List α → W → ℂ) (P : ℕ → M.EntryKernel) (k n : ℕ) :=
  frozenTotal (fun z : U => G.S z.val) (fun z => G.T z.val)
    (fun z => rawData P F hη f z.val) k n

set_option maxHeartbeats 700000 in
theorem rawGain_le (f u v : List α → W → ℂ) (P : ℕ → M.EntryKernel) (k n : ℕ) (B : ℝ)
    (hu : ∀ l x, ‖u l x‖ = 1) (hv : ∀ l x, ‖v l x‖ = 1)
    (he : ∀ l x, (B:ℂ) * (u l x + v l x) = 2*star (f l x)) :
    G.rawGain F hη f P k n ≤ B^2/2 *
      (G.gridGain (fun l => phaseDesign (u l) (F l)) hη P k n +
       G.gridGain (fun l => phaseDesign (v l) (F l)) hη P k n) := by
  unfold rawGain gridGain frozenTotal
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun w _ => ?_
  let S := G.S z.val
  let T := G.T z.val
  let l := S.assignedList w
  let a := listColumn (P (k+1)) W z.val
  by_cases hk : k < (G.T z.val).last
  · simp only [Segment.frozenGain,dite_eq_left hk]
    exact historyGain_multiplier ((S.lagRefines k n).trans (T.spaceRefines k n hk)) w
      (F l) (hη l) a (fun x => star (f l x)) (u l) (v l) B (hu l) (hv l) (he l)
  · simp only [Segment.frozenGain,dite_eq_right hk]
    exact historyGain_multiplier (S.lagRefines k n) w (F l) (hη l) a
      (fun x => star (f l x)) (u l) (v l) B (hu l) (hv l) (he l)

theorem rawGain_sum_le (f : List α → W → ℂ) (P : ℕ → M.EntryKernel) (n : ℕ)
    {B : ℝ} (hB : 0 < B) (hf : ∀ l x, ‖f l x‖ ≤ B) {C : ℝ}
    (h : ∀ A : List α → V →L[ℂ] EuclideanSpace ℂ W,
      ∑ k ∈ range (K+1), G.gridGain A hη P k n ≤ C) :
    ∑ k ∈ range (K+1), G.rawGain F hη f P k n ≤ B^2*C := by
  choose u v hu hv he using fun l x => fit_phase_pair (z := star (f l x)) hB
    (by rw [norm_star]; exact hf l x)
  refine (sum_le_sum fun k _ => G.rawGain_le F hη f u v P k n B hu hv he).trans ?_
  rw [← mul_sum,sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add (h _) (h _)) (show 0 ≤ B^2/2 by positivity)).trans_eq (by ring)

end FitGrid

variable (M) [M.AxisLaws]

set_option maxHeartbeats 1700000 in
/-- On a fixed parent the multiplier
is frozen. Splitting it into two phases and applying the parallelogram
identity to the nonnegative gain reduces the bound to `fit_fixed_lag`. -/
theorem raw_fixed_lag (m₀ : ℕ) {L : ℕ} (hL : 2 ≤ L)
    (hRatio : 2 < (L:ℝ)^((d:ℝ)⁻¹)) {ε : ℝ} (hε : 0 < ε) (he : ε < 1) :
    ∃ C ≥ (0:ℝ), ∃ H ≥ (0:ℝ), ∀ {α V I : Type*} [NormedAddCommGroup V]
      [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Fintype I] {D N K : ℕ}
      {Z : M.ChangeLists α} {side : ProductTileSide} {W : Finset M.IncidenceRow} {U : Finset ℤ}
      (G : FitGrid Z side W U L N K m₀) {P₀ : ℝ}, K ≤ N → scale L N 0 ≤ D →
      M.ChangeBudget Z.marks P₀ D → ∀ A : M.EntryKernel, M.entrySupported (M.matrixBox D) A →
      (∀ p, ‖A p‖ ≤ 1) → ∀ {σ : ℝ}, 0 < σ → ∀ (F : List α → V →L[ℂ] EuclideanSpace ℂ W)
      {η : List α → ℝ} (hη : ∀ l, 0 ≤ η l) (n : ℕ) {B R : ℝ},
      0 < B → 0 ≤ R → (Module.finrank ℂ V:ℝ) ≤ R →
      ∀ (f : I → List α → W → ℂ), (∀ i l x, ‖f i l x‖ ≤ B) →
      let P := M.truncateLevels side hL N A σ
      (∑ i, ∑ k ∈ range (K+1), G.rawGain F hη (f i) P k n) ≤
        (Fintype.card I:ℝ) * B^2 * (D:ℝ)^M.homogeneousDimension *
          (C + H * (P₀+1) * R^ε *
            (2:ℝ)^(((M.rowDimension*d:ℕ):ℝ)*ε*((n:ℝ)-m₀)) * σ^(2*ε)) := by
  obtain ⟨C,hC,H,hH,h⟩ := M.fit_fixed_lag m₀ hL hRatio hε he
  refine ⟨C,hC,H,hH,?_⟩
  intro α V I _ _ _ _ D N K Z side W U G P₀ hK hD hP A hs ha σ hσ F η hη n B R hB hR hdim f hf P
  let E := (D:ℝ)^M.homogeneousDimension *
    (C + H * (P₀+1) * R^ε * (2:ℝ)^(((M.rowDimension*d:ℕ):ℝ)*ε*((n:ℝ)-m₀)) * σ^(2*ε))
  have hfit (F' : List α → V →L[ℂ] EuclideanSpace ℂ W) :
      ∑ k ∈ range (K+1), G.gridGain F' hη P k n ≤ E := by
    have ht := h G hK hD hP A hs ha hσ F' hη n zero_le_one hR (by rwa [one_mul])
    rw [Real.one_rpow,mul_one] at ht
    exact ht
  calc
    _ ≤ ∑ _i : I, B^2*E := sum_le_sum fun i _ => G.rawGain_sum_le F hη (f i) P n hB (hf i) hfit
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; unfold E; ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws] {W : Finset M.IncidenceRow}
  {U : Finset ℤ} {α : Type*} {side : ProductTileSide} {Z : M.ChangeLists α} {L N K m₀ : ℕ}

/-- The terminal level needs its physical column and list geometry
even when the entire retained segment consists of this one level. -/
structure TerminalPosition (S : M.HistoryScheme W α) (Z : M.ChangeLists α)
    (side : ProductTileSide) (z : ℤ) (K m₀ : ℕ) : Prop where
  rows : ∀ x, S.rows x = M.historyRealRow x.val
  first : S.fitSide = side
  depth : S.m₀ = m₀
  labels : S.physical = Z.physical
  levels : S.level = Z.level
  time : S.time K ≤ (2:ℝ)^Z.level K
  column : |(z:ℝ)-S.endpoint K| ≤ S.time K

theorem FitGrid.terminal_of_pos (G : FitGrid Z side W U L N K m₀) (hK : 0 < K) :
    ∀ z ∈ U, TerminalPosition (G.S z) Z side z K m₀ := by
  cases K with
  | zero => omega
  | succ k =>
    intro z hz
    have hp := G.position k (Nat.lt_succ_self k) z hz
    refine ⟨hp.rows,hp.first,hp.depth,hp.labels,hp.levels,?_,
      (testColumn_dist hp.newColumn).trans_eq hp.current.symm⟩
    rw [hp.current,G.size k (Nat.lt_succ_self k),Nat.cast_pow,Nat.cast_ofNat]

theorem ChangeLists.marked_ancestor (Z : M.ChangeLists α) (K : ℕ) (p : M.Point ℤ)
    (hn : Z.physical K (M.digitAddress (Z.level K) p) ≠ []) :
    ∃ q ∈ Z.marks, Z.level K ≤ q.1 ∧ p ∈ M.digitCell q.1 q.2 := by
  induction K with
  | zero =>
    have h := Classical.byContradiction (fun h => hn (Z.initial p h))
    exact ⟨_,Z.contains 0 _ h,le_rfl,(M.digitAddress_eq_iff _ _ _).mp rfl⟩
  | succ k ih =>
    by_cases h : Z.marked (k+1) (M.digitAddress (Z.level (k+1)) p)
    · exact ⟨_,Z.contains (k+1) _ h,le_rfl,(M.digitAddress_eq_iff _ _ _).mp rfl⟩
    · obtain ⟨q,hq,hk,hp⟩ := ih (fun he => hn ((Z.step k p h).trans he))
      exact ⟨q,hq,(Z.anti (Nat.le_succ k)).trans hk,hp⟩

def ChangeLists.terminalEntries (Z : M.ChangeLists α) (side : ProductTileSide) {A : ℝ}
    (hA : 0 < A) : Finset M.MatrixEntry :=
  (Z.marks.biUnion (fun q => M.markNeighborhood hA q.1 q)).map
    (M.productTilePoint side).symm.toEmbedding

def terminalChartRadius (M : GradedModel d) [M.ProductLaws] (m₀ : ℕ) : ℝ :=
  M.gaugeConstant*(M.gaugeConstant*(1+2^m₀)+1)+1

theorem terminalChartRadius_pos (M : GradedModel d) [M.ProductLaws] (m₀ : ℕ) :
    0 < M.terminalChartRadius m₀ := by
  unfold terminalChartRadius
  positivity [M.one_le_gaugeConstant]

theorem terminalEntries_card (M : GradedModel d) [M.ProductLaws] {A : ℝ} (hA : 0 < A) :
    ∃ C ≥ (0:ℝ), ∀ {α : Type*} (Z : M.ChangeLists α) (side : ProductTileSide) {P : ℝ} {D : ℕ},
      M.ChangeBudget Z.marks P D →
      ((Z.terminalEntries side hA).card:ℝ) ≤ C*P*(D:ℝ)^M.homogeneousDimension := by
  obtain ⟨C,hC,h⟩ := M.markNeighborhood_total hA
  refine ⟨C,hC,?_⟩
  intro α Z side P D hp
  rw [ChangeLists.terminalEntries,card_map,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp.total hC)
  rw [mul_sum]
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  exact sum_le_sum fun q _ => by simpa using h q {q.1}

variable [M.AxisLaws]

set_option maxHeartbeats 620000 in
theorem TerminalPosition.mem_terminalEntries {S : M.HistoryScheme W α} {z : ℤ}
    (hp : TerminalPosition S Z side z K m₀) {n : ℕ} (w : S.Record K n)
    (hw : 0 < (S.experiment K n).weight w) (hne : S.assignedList w ≠ [])
    {x : W} (hx : x ∈ (S.experiment K n).compatible w) :
    (x.val,z) ∈ Z.terminalEntries side (M.terminalChartRadius_pos m₀) := by
  obtain ⟨y,hy⟩ := S.last_center w hw
  obtain ⟨_,he,hd⟩ := hy x hx
  rw [hp.labels,hp.levels] at he
  obtain ⟨q,hq,hk,hp'⟩ := Z.marked_ancestor K _ (he ▸ hne)
  refine mem_map.mpr ⟨M.productTilePoint side (x.val,z),
    mem_biUnion.mpr ⟨q,hq,M.mem_markNeighborhood _ ⟨le_rfl,⟨_,hp',?_⟩,
      fun h => (lt_irrefl _ h).elim⟩⟩,Equiv.symm_apply_apply _ _⟩
  rw [hp.rows,M.historyPoint_integral,hp.depth] at hd
  have hs := (M.fitColumn_shift S.first x.val (S.endpoint K) z).trans_le hp.column
  let a := M.gaugeConstant*(M.gaugeConstant*(1+2^m₀)+1)
  have ha : 0 ≤ a := by unfold a; positivity [M.one_le_gaugeConstant]
  have ht := hp.time.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
  rw [← hp.first]
  refine lt_of_le_of_lt ((M.gaugeDist_triangle _ _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add hd hs) (zero_le_one.trans M.one_le_gaugeConstant))) ?_
  rw [← add_one_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left ht ha).trans_lt
    (mul_lt_mul_of_pos_right (lt_add_one a) (by positivity))

def ChangeLists.changedEntries (Z : M.ChangeLists α) (side : ProductTileSide)
    (W : Finset M.IncidenceRow) (U : Finset ℤ) (L N k m₀ : ℕ) :=
  (Z.tiles side W U (scale L N (k+1)) k L m₀).biUnion
    (M.productTile side (scale L N (k+1)))

theorem HistoryScheme.Segment.mem_changedEntries {S : M.HistoryScheme W α} (T : S.Segment)
    {k n : ℕ} {z : ℤ} (hL : 2 ≤ L) (hk : k < T.last) (hz : z ∈ U)
    (hp : ChangePosition S Z side z (scale L N (k+1)) L k m₀)
    (v : S.Record (k+1) n) (hw : 0 < (S.experiment (k+1) n).weight v)
    (hne : S.assignedList (T.previous k n hk v) ≠ S.assignedList v)
    {x : W} (hx : x ∈ (S.experiment (k+1) n).compatible v) :
    (x.val,z) ∈ Z.changedEntries side W U L N k m₀ := by
  have hs := truncationScale_pos hL N (k+1)
  obtain ⟨i,hi,_⟩ := M.productTile_partition side hs x.val z
  have he := (T.locate_change (by omega) hs hk hp v hw hne hx hi).1
  refine mem_biUnion.mpr ⟨i,?_,hi⟩
  rw [ChangeLists.tiles,dite_eq_left hs]
  exact mem_filter.mpr ⟨(M.mem_meetingTiles side hs _ i).mpr
    ⟨_,mem_product.mpr ⟨x.property,hz⟩,hi⟩,he⟩

theorem changedEntries_card (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    (m₀ : ℕ) {L : ℕ} (hL : 2 ≤ L) :
    ∃ C ≥ (0:ℝ), ∀ {α : Type*} {N K D : ℕ} {Z : M.ChangeLists α}
      {side : ProductTileSide} {W : Finset M.IncidenceRow} {U : Finset ℤ}
      (_G : FitGrid Z side W U L N K m₀) {P : ℝ}, K ≤ N → M.ChangeBudget Z.marks P D →
      ∑ k ∈ range K, ((Z.changedEntries side W U L N k m₀).card:ℝ) ≤
        C*(P+1)*(D:ℝ)^M.homogeneousDimension := by
  obtain ⟨C,hC,h⟩ := M.changed_tiles_packed m₀ hL
  refine ⟨C,hC,?_⟩
  intro α N K D Z side W U G P hK hp
  have ht := (h Z side W U hK hp G.size).total
  rw [ChangeLists.tileFamily,sum_sigma] at ht
  refine le_trans (sum_le_sum fun k _ => ?_) ht
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {X Ω V I : Type*} [Fintype X] [Fintype Ω] [Fintype I]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- Sum first over the vector components. On each compatible row
the total payoff is controlled by one scalar majorant independent
of the history. -/
theorem HistoryExperiment.vector_mass (E : HistoryExperiment X Ω)
    (S : Finset Ω) (a : I → Ω → FrozenFit X V)
    (b : X → ℝ) (hb : ∀ x, 0 ≤ b x)
    (h : ∀ v ∈ S, 0 < E.weight v → ∀ x ∈ E.compatible v,
      ∑ i, ‖(a i v).data x‖^2 ≤ b x) :
    ∑ i, ∑ v ∈ S, historyEnergy E v (a i v).design (a i v).penalty (a i v).data ≤ ∑ x, b x := by
  rw [sum_comm]
  calc
    _ ≤ ∑ v ∈ S, ∑ x, E.density v x * b x := by
      refine sum_le_sum fun v hv => ?_
      refine le_trans (sum_le_sum fun i _ => (fitEnergy_bounds _ (E.density_nonneg v)
        (a i v).design (a i v).penalty (a i v).data).2) ?_
      rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sum]
      by_cases hx : x ∈ E.compatible v
      · rcases (E.nonneg v).eq_or_lt with hw | hw
        · simp [HistoryExperiment.density,← hw]
        · exact mul_le_mul_of_nonneg_left (h v hv hw x hx) (E.density_nonneg _ _)
      · simp [HistoryExperiment.density,hx]
    _ ≤ ∑ v, ∑ x, E.density v x * b x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
        sum_nonneg fun x _ => mul_nonneg (E.density_nonneg _ _) (hb _)
    _ = ∑ x, b x := by
      rw [sum_comm]
      simp only [← sum_mul,E.density_sum,one_mul]

namespace GradedModel

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws] {W : Finset M.IncidenceRow}
  {U : Finset ℤ}

def entryMajorant (W : Finset M.IncidenceRow) (D : Finset M.MatrixEntry) (B : ℝ)
    (z : ℤ) (x : W) : ℝ := if (x.val,z) ∈ D then B else 0

theorem entryMajorant_nonneg (W : Finset M.IncidenceRow) (D : Finset M.MatrixEntry)
    {B : ℝ} (hb : 0 ≤ B) (z : ℤ) (x : W) : 0 ≤ entryMajorant W D B z x :=
  ite_nonneg hb le_rfl

theorem entryMajorant_sum (W : Finset M.IncidenceRow) (U : Finset ℤ)
    (D : Finset M.MatrixEntry) {B : ℝ} (hb : 0 ≤ B) :
    ∑ z : U, ∑ x : W, entryMajorant W D B z.val x ≤ B*(D.card:ℝ) := by
  let f (p : M.MatrixEntry) := if p ∈ D then B else 0
  calc
    _ = ∑ p ∈ W ×ˢ U, f p := by
      rw [sum_comm,sum_product,sum_subtype W (fun _ => Iff.rfl)]
      exact sum_congr rfl fun x _ =>
        (sum_subtype U (fun _ => Iff.rfl) (fun z => f (x.val,z))).symm
    _ ≤ B*(D.card:ℝ) := by
      unfold f
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (card_le_card fun p hp => (mem_filter.mp hp).2)) hb

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws] [M.AxisLaws] {W : Finset M.IncidenceRow}
  {U : Finset ℤ} {α V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [Fintype I] {side : ProductTileSide}
  {Z : M.ChangeLists α} {L N K m₀ : ℕ}

open HistoryScheme

namespace FitGrid

variable (G : FitGrid Z side W U L N K m₀)

def listGain (a : List α → FrozenFit W V) (k n : ℕ) :=
  frozenTotal (fun z : U => G.S z.val) (fun z => G.T z.val) (fun _ _ => a) k n

def listInherited (a : List α → FrozenFit W V) (k n : ℕ) :=
  inheritedTotal (fun z : U => G.S z.val) (fun z => G.T z.val) (fun _ _ => a) k n

def listActual (a : List α → FrozenFit W V) (k n : ℕ) :=
  actualTotal (fun z : U => G.S z.val) (fun _ _ => a) k n

variable (a : I → List α → FrozenFit W V) {B : ℝ} (hB : 0 ≤ B)
  (ha : ∀ l x, ∑ i, ‖(a i l).data x‖^2 ≤ B)

set_option maxHeartbeats 980000 in
include hB ha in
theorem terminal_list_mass (n : ℕ)
    (hp : ∀ z ∈ U, TerminalPosition (G.S z) Z side z K m₀)
    (h0 : ∀ i, (a i []).data = 0) :
    ∑ i, G.listInherited (a i) K n ≤
      B*((Z.terminalEntries side (M.terminalChartRadius_pos m₀)).card:ℝ) := by
  let D := Z.terminalEntries side (M.terminalChartRadius_pos m₀)
  unfold listInherited inheritedTotal
  rw [sum_comm]
  refine le_trans ?_ (entryMajorant_sum W U D hB)
  refine sum_le_sum fun z _ => ?_
  let S := G.S z.val
  let E := S.experiment K (n+1)
  let f (v : S.Record K (n+1)) := S.assignedList (S.lagParent K n v)
  have hk : ¬ K < (G.T z.val).last := by rw [G.last z.val z.property]; exact lt_irrefl _
  simp only [Segment.inherited,dite_eq_right hk]
  refine E.vector_mass univ (fun i v => a i (f v)) _ (entryMajorant_nonneg W D hB z.val) ?_
  intro v _ hw x hx
  by_cases he : f v = []
  · simpa [he,h0] using entryMajorant_nonneg W D hB z.val x
  have hr := S.lagRefines K n
  have hx' := hr.subset v hx
  have hd : (x.val,z.val) ∈ D :=
    (hp _ z.property).mem_terminalEntries _ (hr.positive_parent v hw hx) he hx'
  rw [entryMajorant,ite_eq_left hd]
  exact ha _ _

set_option maxHeartbeats 1200000 in
include hB ha in
theorem changed_list_mass (hL : 2 ≤ L) {k : ℕ} (hk : k < K) (n : ℕ) :
    ∑ i, (G.listInherited (a i) k n - G.listActual (a i) (k+1) n) ≤
      B*((Z.changedEntries side W U L N k m₀).card:ℝ) := by
  let D := Z.changedEntries side W U L N k m₀
  simp only [listInherited,inheritedTotal,listActual,actualTotal,← sum_sub_distrib]
  rw [sum_comm]
  refine le_trans ?_ (entryMajorant_sum W U D hB)
  refine sum_le_sum fun z _ => ?_
  let S := G.S z.val
  let T := G.T z.val
  let E := S.experiment (k+1) n
  have hk' : k < T.last := hk.trans_eq (G.last _ z.property).symm
  let f (v : S.Record (k+1) n) := S.assignedList (T.previous k n hk' v)
  let R := univ.filter (fun v : S.Record (k+1) n => f v ≠ S.assignedList v)
  refine le_trans ?_ (E.vector_mass R (fun i v => a i (f v)) _
    (entryMajorant_nonneg W D hB z.val) ?_)
  · refine sum_le_sum fun i _ => ?_
    exact T.inherited_sub_mixed (fun _ => a i) k n hk' (fun _ => rfl) (fun _ => rfl)
  · intro v hv hw x hx
    have hd := T.mem_changedEntries hL hk' z.property (G.position k hk _ z.property)
      v hw (mem_filter.mp hv).2 hx
    rw [entryMajorant,ite_eq_left hd]
    exact ha _ _

set_option maxHeartbeats 1150000 in
include hB ha in
theorem listGain_total (hL : 2 ≤ L) (n : ℕ)
    (hp : ∀ z ∈ U, TerminalPosition (G.S z) Z side z K m₀)
    (h0 : ∀ i, (a i []).data = 0) :
    ∑ i, ∑ k ∈ range (K+1), G.listGain (a i) k n ≤
      B*((Z.terminalEntries side (M.terminalChartRadius_pos m₀)).card:ℝ) +
        B * ∑ k ∈ range K, ((Z.changedEntries side W U L N k m₀).card:ℝ) := by
  have ht (i) : ∑ k ∈ range (K+1), G.listGain (a i) k n =
      G.listInherited (a i) K n - G.listActual (a i) 0 n +
        ∑ k ∈ range K, (G.listInherited (a i) k n - G.listActual (a i) (k+1) n) :=
    spatial_telescope (fun z : U => G.S z.val) (fun z => G.T z.val) (fun _ _ => a i) K n
  simp_rw [ht]
  rw [sum_add_distrib,sum_sub_distrib]
  refine add_le_add ((sub_le_self _ ?_).trans (G.terminal_list_mass a hB ha n hp h0)) ?_
  · exact sum_nonneg fun i _ => sum_nonneg fun z _ =>
      (G.S z.val).actual_nonneg (fun _ => a i) 0 n
  · rw [sum_comm,mul_sum]
    exact sum_le_sum fun k hk => G.changed_list_mass a hB ha hL (mem_range.mp hk) n

end FitGrid

variable (M)

set_option maxHeartbeats 980000 in
/-- All vector data changing only with the list satisfy the bound.
Neither the dimension nor the choice of design enters its constant. -/
theorem vector_fixed_lag (m₀ : ℕ) {L : ℕ} (hL : 2 ≤ L) :
    ∃ C ≥ (0:ℝ), ∀ {α V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [FiniteDimensional ℂ V] [Fintype I] {D N K : ℕ} {Z : M.ChangeLists α}
      {side : ProductTileSide} {W : Finset M.IncidenceRow} {U : Finset ℤ}
      (G : FitGrid Z side W U L N K m₀) {P B : ℝ}, K ≤ N → M.ChangeBudget Z.marks P D →
      (∀ z ∈ U, TerminalPosition (G.S z) Z side z K m₀) →
      0 ≤ B → ∀ (a : I → List α → FrozenFit W V), (∀ i, (a i []).data = 0) →
      (∀ l x, ∑ i, ‖(a i l).data x‖^2 ≤ B) → ∀ n : ℕ,
      ∑ i, ∑ k ∈ range (K+1), G.listGain (a i) k n ≤
        C*(P+1)*B*(D:ℝ)^M.homogeneousDimension := by
  obtain ⟨E,hE,ht⟩ := M.terminalEntries_card (M.terminalChartRadius_pos m₀)
  obtain ⟨J,hJ,hc⟩ := M.changedEntries_card m₀ hL
  refine ⟨E+J,add_nonneg hE hJ,?_⟩
  intro α V I _ _ _ _ D N K Z side W U G P B hK hp hterm hB a h0 ha n
  refine (G.listGain_total a hB ha hL n hterm h0).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (ht Z side hp) hB)
      (mul_le_mul_of_nonneg_left (hc G hK hp) hB)).trans ?_)
  have hn : 0 ≤ E*B*(D:ℝ)^M.homogeneousDimension := by positivity
  linarith only [hn]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {X V I α : Type*} [Fintype X] [Fintype I]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def productFitData (F : I × I → List α → V →L[ℂ] EuclideanSpace ℂ X)
    {η : I × I → List α → ℝ} (hη : ∀ j l, 0 ≤ η j l)
    (f : I → List α → X → ℂ) (j : I × I) (l : List α) : FrozenFit X V :=
  ⟨F j l,η j l,hη j l,WithLp.toLp 2 fun x => star (f j.1 l x)*f j.2 l x⟩

theorem productFitData_mass (F : I × I → List α → V →L[ℂ] EuclideanSpace ℂ X)
    {η : I × I → List α → ℝ} (hη : ∀ j l, 0 ≤ η j l)
    (f : I → List α → X → ℂ) (l : List α) (x : X) :
    ∑ j, ‖(productFitData F hη f j l).data x‖^2 = (∑ i, ‖f i l x‖^2)^2 := by
  rw [Fintype.sum_prod_type]
  change (∑ i, ∑ j, ‖star (f i l x)*f j l x‖^2) = _
  simp only [norm_mul,norm_star,mul_pow,← mul_sum,← sum_mul]
  ring

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

set_option maxHeartbeats 950000 in
/-- The terminal charge is supported
near a marked ancestor. At every interior change the charge is supported
on the exceptional finer tiles. The design may vary with the component
pair, so the estimate also covers translated character systems. -/
theorem product_fixed_lag (m₀ : ℕ) {L : ℕ} (hL : 2 ≤ L) :
    ∃ C ≥ (0:ℝ), ∀ {α V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [FiniteDimensional ℂ V] [Fintype I] {D N K : ℕ} {Z : M.ChangeLists α}
      {side : ProductTileSide} {W : Finset M.IncidenceRow} {U : Finset ℤ}
      (G : FitGrid Z side W U L N K m₀) {P B : ℝ}, K ≤ N → M.ChangeBudget Z.marks P D →
      (∀ z ∈ U, TerminalPosition (G.S z) Z side z K m₀) →
      ∀ (F : I × I → List α → V →L[ℂ] EuclideanSpace ℂ W)
        {η : I × I → List α → ℝ} (hη : ∀ j l, 0 ≤ η j l) (f : I → List α → W → ℂ),
        (∀ i x, f i [] x = 0) → (∀ l x, ∑ i, ‖f i l x‖^2 ≤ B) → ∀ n : ℕ,
        ∑ j, ∑ k ∈ range (K+1), G.listGain (productFitData F hη f j) k n ≤
          C*(P+1)*B^2*(D:ℝ)^M.homogeneousDimension := by
  obtain ⟨C,hC,h⟩ := M.vector_fixed_lag m₀ hL
  refine ⟨C,hC,?_⟩
  intro α V I _ _ _ _ D N K Z side W U G P B hK hp ht F η hη f h0 hf n
  refine h G hK hp ht (sq_nonneg B) (productFitData F hη f) ?_ ?_ n
  · intro j
    ext x
    change star (f j.1 [] x)*f j.2 [] x = 0
    rw [h0,h0,mul_zero]
  · intro l x
    rw [productFitData_mass]
    exact pow_le_pow_left₀ (sum_nonneg fun i _ => sq_nonneg _) (hf l x) _

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

def lagWeight (j : ℕ) (m : ℤ) : ℝ := min 1 (2^((j : ℝ)-(m : ℝ)))

private theorem sum_gap_geometric {S : Finset ℤ} (g : ℤ → ℤ) (hinj : Function.Injective g)
    (hg : ∀ m ∈ S, 0 ≤ g m) {a : ℝ} (ha : 0 < a) :
    (∑ m ∈ S, (2 : ℝ)^(-a*(g m : ℝ))) ≤ (1-(2 : ℝ)^(-a))⁻¹ := by
  let q : ℝ := 2^(-a)
  let f (m : ℤ) := (g m).toNat
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := by
    dsimp [q]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha)
  have hf (m : ℤ) (hm : m ∈ S) : (f m : ℝ) = (g m : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (hg m hm)
  have hi : (↑S : Set ℤ).InjOn f := by
    intro x hx y hy he
    apply hinj
    have hz := congrArg (fun z : ℕ => (z : ℤ)) he
    simpa only [f,Int.toNat_of_nonneg (hg x hx),Int.toNat_of_nonneg (hg y hy)] using hz
  calc
    _ = ∑ m ∈ S, q^(f m) := by
      refine sum_congr rfl fun m hm => ?_
      dsimp only [q]
      rw [← Real.rpow_mul_natCast (by norm_num),hf m hm]
    _ = ∑ z ∈ S.image f, q^z := (sum_image hi).symm
    _ ≤ ∑' z : ℕ, q^z := (summable_geometric_of_lt_one hq₀ hq₁).sum_le_tsum _ (fun _ _ => by positivity)
    _ = _ := tsum_geometric_of_lt_one hq₀ hq₁

set_option maxHeartbeats 1250000 in
/-- Both bounds are uniform in the endpoint of the finite lag interval. -/
theorem lag_weights (m₀ j : ℕ) (M : ℤ) {ν : ℝ} (hν : 0 < ν) (hν₁ : ν < 1) :
    let s := Icc (-(m₀ : ℤ)) M
    (∑ m ∈ s, lagWeight j m) ≤ ((m₀ : ℝ)+3)*(j+1) ∧
    (∑ m ∈ s, lagWeight j m*(2 : ℝ)^(ν*m)) ≤
      ((1-(2 : ℝ)^(-ν))⁻¹+(1-(2 : ℝ)^(-(1-ν)))⁻¹)*(2 : ℝ)^(ν*j) := by
  intro s
  let S := s.filter (fun m => m ≤ (j : ℤ))
  let T := s.filter (fun m => (j : ℤ) < m)
  have hSplit (F : ℤ → ℝ) : (∑ m ∈ s, F m) = (∑ m ∈ S, F m)+(∑ m ∈ T, F m) := by
    symm
    simpa only [S,T,not_le] using sum_filter_add_sum_filter_not s (fun m : ℤ => m ≤ (j : ℤ)) F
  have hLeft (m : ℤ) (hm : m ∈ S) : lagWeight j m = 1 := by
    have h : (m : ℝ) ≤ j := by exact_mod_cast (mem_filter.mp hm).2
    exact min_eq_left (Real.one_le_rpow (by norm_num) (sub_nonneg.mpr h))
  have hRight (m : ℤ) (hm : m ∈ T) : lagWeight j m = 2^((j : ℝ)-m) := by
    have h : (j : ℝ) ≤ m := by exact_mod_cast (mem_filter.mp hm).2.le
    exact min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (sub_nonpos.mpr h))
  have hCard : (S.card : ℝ) ≤ (m₀ : ℝ)+j+1 := by
    have hSub : S ⊆ Icc (-(m₀ : ℤ)) (j : ℤ) := fun m hm =>
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hm).1).1,(mem_filter.mp hm).2⟩
    refine (Nat.cast_le.mpr (card_le_card hSub)).trans_eq ?_
    rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  have hTg (m : ℤ) (hm : m ∈ T) : 0 ≤ m-(j : ℤ) := sub_nonneg.mpr (mem_filter.mp hm).2.le
  have hSg (m : ℤ) (hm : m ∈ S) : 0 ≤ (j : ℤ)-m := sub_nonneg.mpr (mem_filter.mp hm).2
  have hInjT : Function.Injective (fun m : ℤ => m-(j : ℤ)) := fun a b h => by
    change a-(j : ℤ) = b-(j : ℤ) at h
    omega
  have hInjS : Function.Injective (fun m : ℤ => (j : ℤ)-m) := fun a b h => by
    change (j : ℤ)-a = (j : ℤ)-b at h
    omega
  constructor
  · rw [hSplit]
    have hS : (∑ m ∈ S, lagWeight j m) = S.card := by simp [sum_congr rfl hLeft]
    have hT : (∑ m ∈ T, lagWeight j m) ≤ 2 := by
      have he : (∑ m ∈ T, lagWeight j m) = ∑ m ∈ T, (2 : ℝ)^(-(1 : ℝ)*(m-(j : ℤ) : ℤ)) := by
        refine sum_congr rfl fun m hm => ?_
        rw [hRight m hm]
        push_cast
        congr 1 <;> ring
      rw [he]
      refine (sum_gap_geometric (fun m => m-(j : ℤ)) hInjT hTg (by norm_num : (0 : ℝ) < 1)).trans_eq ?_
      norm_num [Real.rpow_neg_one]
    rw [hS]
    nlinarith only [hCard,hT,mul_nonneg (Nat.cast_nonneg (α := ℝ) m₀) (Nat.cast_nonneg (α := ℝ) j)]
  · rw [hSplit]
    let J : ℝ := 2^(ν*j)
    have hJ : 0 ≤ J := by dsimp [J]; positivity
    have hS : (∑ m ∈ S, lagWeight j m*(2 : ℝ)^(ν*m)) ≤ J*(1-(2 : ℝ)^(-ν))⁻¹ := by
      have he : (∑ m ∈ S, lagWeight j m*(2 : ℝ)^(ν*m)) =
          J*∑ m ∈ S, (2 : ℝ)^(-ν*((j : ℤ)-m : ℤ)) := by
        rw [mul_sum]
        refine sum_congr rfl fun m hm => ?_
        rw [hLeft m hm,one_mul]
        dsimp only [J]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        push_cast
        congr 1 <;> ring
      rw [he]
      exact mul_le_mul_of_nonneg_left (sum_gap_geometric (fun m => (j : ℤ)-m) hInjS hSg hν) hJ
    have hT : (∑ m ∈ T, lagWeight j m*(2 : ℝ)^(ν*m)) ≤ J*(1-(2 : ℝ)^(-(1-ν)))⁻¹ := by
      have he : (∑ m ∈ T, lagWeight j m*(2 : ℝ)^(ν*m)) =
          J*∑ m ∈ T, (2 : ℝ)^(-(1-ν)*(m-(j : ℤ) : ℤ)) := by
        rw [mul_sum]
        refine sum_congr rfl fun m hm => ?_
        rw [hRight m hm]
        dsimp only [J]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        push_cast
        congr 1 <;> ring
      rw [he]
      exact mul_le_mul_of_nonneg_left
        (sum_gap_geometric (fun m => m-(j : ℤ)) hInjT hTg (sub_pos.mpr hν₁)) hJ
    exact (add_le_add hS hT).trans_eq (by dsimp only [J]; ring)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

def lagSeries (ν : ℝ) : ℝ := (1-(2:ℝ)^(-ν))⁻¹+(1-(2:ℝ)^(-(1-ν)))⁻¹

theorem lagSeries_nonneg {ν : ℝ} (hν : 0 < ν) (hv : ν < 1) : 0 ≤ lagSeries ν := by
  have h (a : ℝ) (ha : 0 ≤ a) : 0 ≤ (1-(2:ℝ)^(-a))⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos
      (by norm_num) (neg_nonpos.mpr ha)))
  exact add_nonneg (h ν hν.le) (h _ (sub_nonneg.mpr hv.le))

theorem lagFactor_weight (m₀ n j : ℕ) :
    lagFactor m₀ n j = lagWeight j ((n:ℤ)-m₀) := by
  rw [lagFactor_eq,lagWeight,← Real.rpow_intCast]
  simp

theorem lagFactor_sums (m₀ j N : ℕ) {ν : ℝ} (hν : 0 < ν) (hv : ν < 1) :
    (∑ n ∈ range N, lagFactor m₀ n j) ≤ ((m₀:ℝ)+3)*(j+1) ∧
    (∑ n ∈ range N, lagFactor m₀ n j * (2:ℝ)^(ν*((n:ℝ)-m₀))) ≤
      lagSeries ν * (2:ℝ)^(ν*j) := by
  let f (n : ℕ) := (n:ℤ)-m₀
  let S := Icc (-(m₀:ℤ)) (N:ℤ)
  have hf : Function.Injective f := by
    intro i l h
    unfold f at h
    omega
  have hsub : (range N).image f ⊆ S := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    rw [mem_range] at hn
    exact mem_Icc.mpr (by unfold f; omega)
  have ht (g : ℤ → ℝ) (hg : ∀ m, 0 ≤ g m) :
      ∑ n ∈ range N, g (f n) ≤ ∑ m ∈ S, g m := by
    rw [← sum_image hf.injOn]
    exact sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hg m
  obtain ⟨ha,hb⟩ := lag_weights m₀ j (N:ℤ) hν hv
  have hw (m : ℤ) : 0 ≤ lagWeight j m := by unfold lagWeight; positivity
  constructor
  · simp_rw [lagFactor_weight]
    exact (ht (lagWeight j) hw).trans ha
  · have h := (ht (fun m => lagWeight j m * (2:ℝ)^(ν*m))
      (fun m => mul_nonneg (hw m) (by positivity))).trans hb
    simpa only [lagFactor_weight,lagSeries,f,Int.cast_sub,Int.cast_natCast] using h

theorem lagFactor_bound (m₀ j N : ℕ) {ν a b : ℝ} (hν : 0 < ν) (hv : ν < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (g : ℕ → ℝ)
    (hg : ∀ n, g n ≤ a + b*(2:ℝ)^(ν*((n:ℝ)-m₀))) :
    ∑ n ∈ range N, lagFactor m₀ n j * g n ≤
      ((m₀:ℝ)+3)*a*(j+1) + lagSeries ν*b*(2:ℝ)^(ν*j) := by
  obtain ⟨h₁,h₂⟩ := lagFactor_sums m₀ j N hν hv
  calc
    _ ≤ ∑ n ∈ range N, (lagFactor m₀ n j*a +
        lagFactor m₀ n j * (2:ℝ)^(ν*((n:ℝ)-m₀)) * b) := by
      refine sum_le_sum fun n _ => (mul_le_mul_of_nonneg_left (hg n)
        (lagFactor_nonneg _ _ _)).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,← sum_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_right h₁ ha)
        (mul_le_mul_of_nonneg_right h₂ hb)).trans_eq (by ring)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

universe u v w x

variable {d : ℕ} {M : GradedModel.{u} d} [M.ProductLaws] {W : Finset M.IncidenceRow}
  {U : Finset ℤ} {α V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {side : ProductTileSide} {Z : M.ChangeLists α} {L N K m₀ : ℕ}

open HistoryScheme

namespace FitGrid

/-- A family of retained good charts, indexed at each physical column.
The same observations are used for all components and subdivisions. -/
structure Targets (G : FitGrid Z side W U L N K m₀) (A B : ℝ)
    (I : ℕ → U → Type*) [∀ k z, Fintype (I k z)] where
  family : ∀ k (z : U), (G.S z.val).TargetFamily k A B (I k z)
  depth : ∀ z ∈ U, (G.S z).m₀ = m₀
  coherent : ∀ k ≤ K, ∀ z ∈ U, (G.S z).Coherent L k
  separated : ∀ k ≤ K, ∀ z ∈ U, (G.S z).Separated k

def Targets.total {G : FitGrid Z side W U L N K m₀} {A B : ℝ}
    {I : ℕ → U → Type*} [∀ k z, Fintype (I k z)]
    (F : G.Targets A B I) {Λ : Type*} [Fintype Λ]
    (a : Λ → U → ℕ → List α → FrozenFit W V) (j : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ range (K+1), ∑ l, ∑ z, (F.family k z).integral (a l z) j

end FitGrid

variable (M)

def GainEstimate (A B ν C : ℝ) (L m₀ : ℕ) : Prop :=
  ∀ {α : Type v} {V : Type w} {Λ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Fintype Λ] {N K : ℕ} {Z : M.ChangeLists α}
    {side : ProductTileSide} {W : Finset M.IncidenceRow} {U : Finset ℤ}
    {G : FitGrid Z side W U L N K m₀} {I : ℕ → U → Type x} [∀ k z, Fintype (I k z)]
    (F : G.Targets A B I) (a : Λ → U → ℕ → List α → FrozenFit W V) {x y : ℝ},
    0 ≤ x → 0 ≤ y → (∀ n,
      ∑ l, ∑ k ∈ range (K+1),
        frozenTotal (fun z : U => G.S z.val) (fun z => G.T z.val) (a l) k n ≤
        x + y*(2:ℝ)^(ν*((n:ℝ)-m₀))) → ∀ j : ℕ,
      F.total a j ≤ ENNReal.ofReal (C*(x*(j+1)+y*(2:ℝ)^(ν*j)))

variable [M.AxisLaws]

set_option maxHeartbeats 1250000 in
theorem gain_estimate {A B ν : ℝ} (hA : 1 ≤ A) (hB : 0 < B) (hBA : B ≤ A)
    {L : ℕ} (hL : 2 ≤ L) (hRatio : 2 < (L:ℝ)^((d:ℝ)⁻¹)) (hν : 0 < ν) (hv : ν < 1) :
    ∃ m₀ : ℕ, ∃ C ≥ (0:ℝ), GainEstimate.{u,v,w,x} M A B ν C L m₀ := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  obtain ⟨m₀,C,hC,h⟩ := M.gain_by_lag hA hB hBA hl hRatio
  let D := max ((m₀:ℝ)+3) (lagSeries ν)
  have hD : 0 ≤ D := le_trans (by positivity : (0:ℝ) ≤ m₀+3) (le_max_left _ _)
  refine ⟨m₀,C*D,mul_nonneg hC hD,?_⟩
  intro α V Λ _ _ _ _ N K Z side W U G I _ F a x y hx hy hf j
  let t (z : U) := (G.S z.val).time 0
  have ht (z : U) : 0 ≤ t z := zero_le_one.trans ((G.S z.val).ht _)
  have ht₀ : 0 < 1+∑ z, t z := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun z _ => ht z)
  obtain ⟨R,hr⟩ := h _ ht₀
  have hg := hr (fun z : U => G.S z.val) (fun z => G.T z.val) a (range (K+1)) F.family
    (fun z => F.depth _ z.property)
    (fun z => (single_le_sum (f := t) (fun z _ => ht z) (mem_univ z)).trans
      (le_add_of_nonneg_left zero_le_one))
    (fun k hk z => (Nat.le_of_lt_succ (mem_range.mp hk)).trans_eq (G.last _ z.property).symm)
    (fun k hk z => F.coherent k (Nat.le_of_lt_succ (mem_range.mp hk)) _ z.property)
    (fun k hk z => F.separated k (Nat.le_of_lt_succ (mem_range.mp hk)) _ z.property) j
  refine hg.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc C D]
  refine mul_le_mul_of_nonneg_left ((lagFactor_bound m₀ j R hν hv hx hy _
    (fun n => by rw [sum_comm]; exact hf n)).trans ?_) hC
  rw [mul_add D,← mul_assoc D,← mul_assoc D]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hx) (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hy) (by positivity))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

universe u v w x

variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws]

/-- The coefficient of j+1 is uniform in the list, the design and the
penalty. The packing factor and the fitting dimension occur only in
the second term. -/
def KernelFitBound (A B ε C H : ℝ) (L m₀ : ℕ) : Prop :=
  ∀ {α : Type v} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {D N K : ℕ} {Z : M.ChangeLists α} {side : ProductTileSide}
    {W : Finset M.IncidenceRow} {U : Finset ℤ} {G : FitGrid Z side W U L N K m₀}
    {I : ℕ → U → Type x} [∀ k z, Fintype (I k z)] (T : G.Targets A B I) {P : ℝ},
    K ≤ N → ∀ hL : 2 ≤ L, scale L N 0 ≤ D → M.ChangeBudget Z.marks P D →
    ∀ a : M.EntryKernel, M.entrySupported (M.matrixBox D) a → (∀ p, ‖a p‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → ∀ (F : List α → V →L[ℂ] EuclideanSpace ℂ W)
      {η : List α → ℝ} (hη : ∀ l, 0 ≤ η l) {p R : ℝ},
    0 ≤ p → 0 ≤ R → (Module.finrank ℂ V:ℝ) ≤ p*R → ∀ j : ℕ,
    let Q := M.truncateLevels side hL N a σ
    T.total (fun (_ : Unit) (z : U) => kernelData Q F hη z.val) j ≤
      ENNReal.ofReal ((D:ℝ)^M.homogeneousDimension *
        (C*(j+1) + H*((P+1)*p^ε)*R^ε*(2:ℝ)^(((M.rowDimension*d:ℕ):ℝ)*ε*j)*σ^(2*ε)))

def RawFitBound (A B ε C H : ℝ) (L m₀ : ℕ) : Prop :=
  ∀ {α : Type v} {V : Type w} {J : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Fintype J] {D N K : ℕ} {Z : M.ChangeLists α}
    {side : ProductTileSide} {W : Finset M.IncidenceRow} {U : Finset ℤ}
    {G : FitGrid Z side W U L N K m₀} {I : ℕ → U → Type x} [∀ k z, Fintype (I k z)]
    (T : G.Targets A B I) {P : ℝ}, K ≤ N → ∀ hL : 2 ≤ L, scale L N 0 ≤ D →
    M.ChangeBudget Z.marks P D → ∀ a : M.EntryKernel, M.entrySupported (M.matrixBox D) a →
    (∀ p, ‖a p‖ ≤ 1) → ∀ {σ : ℝ}, 0 < σ → ∀ (F : List α → V →L[ℂ] EuclideanSpace ℂ W)
    {η : List α → ℝ} (hη : ∀ l, 0 ≤ η l) {b R : ℝ},
    0 < b → 0 ≤ R → (Module.finrank ℂ V:ℝ) ≤ R →
    ∀ (f : J → List α → W → ℂ), (∀ i l x, ‖f i l x‖ ≤ b) → ∀ j : ℕ,
    let Q := M.truncateLevels side hL N a σ
    T.total (fun i (z : U) => rawData Q F hη (f i) z.val) j ≤
      ENNReal.ofReal ((Fintype.card J:ℝ)*b^2*(D:ℝ)^M.homogeneousDimension *
        (C*(j+1) + H*(P+1)*R^ε*(2:ℝ)^(((M.rowDimension*d:ℕ):ℝ)*ε*j)*σ^(2*ε)))

def ProductFitBound (A B C : ℝ) (L m₀ : ℕ) : Prop :=
  ∀ {α : Type v} {V : Type w} {J : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Fintype J] {D N K : ℕ} {Z : M.ChangeLists α}
    {side : ProductTileSide} {W : Finset M.IncidenceRow} {U : Finset ℤ}
    {G : FitGrid Z side W U L N K m₀} {I : ℕ → U → Type x} [∀ k z, Fintype (I k z)]
    (T : G.Targets A B I) {P b : ℝ}, K ≤ N → M.ChangeBudget Z.marks P D →
    (∀ z ∈ U, TerminalPosition (G.S z) Z side z K m₀) →
    ∀ (F : J × J → List α → V →L[ℂ] EuclideanSpace ℂ W)
      {η : J × J → List α → ℝ} (hη : ∀ i l, 0 ≤ η i l) (f : J → List α → W → ℂ),
      (∀ i x, f i [] x = 0) → (∀ l x, ∑ i, ‖f i l x‖^2 ≤ b) → ∀ j : ℕ,
      T.total (fun i _ _ => productFitData F hη f i) j ≤
        ENNReal.ofReal (C*(P+1)*b^2*(D:ℝ)^M.homogeneousDimension*(j+1))

variable [M.AxisLaws] {A B ε C : ℝ} {m₀ L : ℕ}

set_option maxHeartbeats 620000 in
theorem kernel_fit_bounds (hL : 2 ≤ L) (hRatio : 2 < (L:ℝ)^((d:ℝ)⁻¹))
    (hε : 0 < ε) (he : ε < 1) (hC : 0 ≤ C)
    (h : GainEstimate.{u,v,w,x} M A B (((M.rowDimension*d:ℕ):ℝ)*ε) C L m₀) :
    ∃ E ≥ (0:ℝ), ∃ H ≥ (0:ℝ), KernelFitBound.{u,v,w,x} M A B ε E H L m₀ := by
  obtain ⟨E,hE,H,hH,hf⟩ := M.fit_fixed_lag m₀ hL hRatio hε he
  refine ⟨C*E,mul_nonneg hC hE,C*H,mul_nonneg hC hH,?_⟩
  intro α V _ _ _ D N K Z side W U G I _ T P hk _ hd hp a hs ha σ hσ F η hη p R h₁ h₂ hr j Q
  have hP := hp.nonneg
  refine (h (α := α) (V := V) (Λ := Unit) T (fun (_ : Unit) (z : U) => kernelData Q F hη z.val)
    (x := (D:ℝ)^M.homogeneousDimension*E)
    (y := (D:ℝ)^M.homogeneousDimension*H*((P+1)*p^ε)*R^ε*σ^(2*ε))
    (by positivity) (by positivity) ?_ j).trans_eq ?_
  · intro n
    rw [Fintype.sum_unique]
    exact (hf G hk hd hp a hs ha hσ F hη n h₁ h₂ hr).trans_eq (by ring)
  · exact congrArg ENNReal.ofReal (by ring)

set_option maxHeartbeats 620000 in
theorem raw_fit_bounds (hL : 2 ≤ L) (hRatio : 2 < (L:ℝ)^((d:ℝ)⁻¹))
    (hε : 0 < ε) (he : ε < 1) (hC : 0 ≤ C)
    (h : GainEstimate.{u,v,w,x} M A B (((M.rowDimension*d:ℕ):ℝ)*ε) C L m₀) :
    ∃ E ≥ (0:ℝ), ∃ H ≥ (0:ℝ), RawFitBound.{u,v,w,x} M A B ε E H L m₀ := by
  obtain ⟨E,hE,H,hH,hf⟩ := M.raw_fixed_lag m₀ hL hRatio hε he
  refine ⟨C*E,mul_nonneg hC hE,C*H,mul_nonneg hC hH,?_⟩
  intro α V J _ _ _ _ D N K Z side W U G I _ T P hk _ hd hp a hs ha σ hσ F η hη b R hb hR hr f hu j Q
  have hP := hp.nonneg
  let D₁ := (Fintype.card J:ℝ)*b^2*(D:ℝ)^M.homogeneousDimension
  have hd₁ : 0 ≤ D₁ := by unfold D₁; positivity
  refine (h (α := α) (V := V) (Λ := J) T (fun i (z : U) => rawData Q F hη (f i) z.val)
    (x := D₁*E) (y := D₁*H*(P+1)*R^ε*σ^(2*ε)) (by positivity) (by positivity) ?_ j).trans_eq ?_
  · intro n
    exact (hf G hk hd hp a hs ha hσ F hη n hb hR hr f hu).trans_eq (by unfold D₁; ring)
  · exact congrArg ENNReal.ofReal (by unfold D₁; ring)

set_option maxHeartbeats 620000 in
theorem product_fit_bounds {ν : ℝ} (hL : 2 ≤ L) (hC : 0 ≤ C)
    (h : GainEstimate.{u,v,w,x} M A B ν C L m₀) :
    ∃ E ≥ (0:ℝ), ProductFitBound.{u,v,w,x} M A B E L m₀ := by
  obtain ⟨E,hE,hf⟩ := M.product_fixed_lag m₀ hL
  refine ⟨C*E,mul_nonneg hC hE,?_⟩
  intro α V J _ _ _ _ D N K Z side W U G I _ T P b hk hp ht F η hη f h0 hb j
  have hP := hp.nonneg
  refine (h (α := α) (V := V) (Λ := J × J) T (fun i _ _ => productFitData F hη f i)
    (x := E*(P+1)*b^2*(D:ℝ)^M.homogeneousDimension) (y := 0) (by positivity) le_rfl ?_ j).trans_eq ?_
  · intro n
    rw [zero_mul,add_zero]
    exact hf G hk hp ht F hη f h0 hb n
  · exact congrArg ENNReal.ofReal (by ring)

set_option maxHeartbeats 1100000 in
/-- The three estimates share a
single history depth m₀ for either choice of vertex and every j ≥ 0. -/
theorem fit_bounds (hA : 1 ≤ A) (hB : 0 < B) (hBA : B ≤ A)
    (hL : 2 ≤ L) (hRatio : 2 < (L:ℝ)^((d:ℝ)⁻¹))
    (hε : 0 < ε) (he : ε < 1 / ((M.rowDimension*d:ℕ):ℝ)) :
    ∃ m₀ : ℕ, (∃ E ≥ (0:ℝ), ∃ H ≥ (0:ℝ), KernelFitBound.{u,v,w,x} M A B ε E H L m₀) ∧
      (∃ E ≥ (0:ℝ), ∃ H ≥ (0:ℝ), RawFitBound.{u,v,w,x} M A B ε E H L m₀) ∧
      (∃ E ≥ (0:ℝ), ProductFitBound.{u,v,w,x} M A B E L m₀) := by
  have hd : 0 < ((M.rowDimension*d:ℕ):ℝ) := by
    rcases (Nat.cast_nonneg (M.rowDimension*d) (α := ℝ)).eq_or_lt with hz|hz
    · rw [← hz,div_zero] at he
      exact False.elim ((not_lt_of_ge hε.le) he)
    · exact hz
  have hd₁ : 1 ≤ ((M.rowDimension*d:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ M.rowDimension*d from Nat.cast_pos.mp hd)
  have he' := he.trans_le (div_le_self zero_le_one hd₁)
  have hv : ((M.rowDimension*d:ℕ):ℝ)*ε < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hd).mp he
  obtain ⟨m₀,C,hC,h⟩ := gain_estimate.{u,v,w,x} M hA hB hBA hL hRatio (mul_pos hd hε) hv
  exact ⟨m₀,M.kernel_fit_bounds hL hRatio hε he' hC h,M.raw_fit_bounds hL hRatio hε he' hC h,
    M.product_fit_bounds hL hC h⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Real
namespace NilpotentActions

set_option maxHeartbeats 510000 in
/-- With the frequency chosen afresh
at scale 2n, every full-period sum vanishes while the modulus of each
half-period mean is at least 2/π. -/
theorem varying_phase_test {n : ℕ} (hn : 0 < n) :
    let z := Complex.exp (Complex.I * ((π/(n:ℝ):ℝ):ℂ))
    (∀ a : ℤ, ∑ x ∈ range (2*n), z^(a+(x:ℤ)) = 0) ∧
    ∀ a : ℤ, 2/π ≤ ‖∑ x ∈ range n, z^(a+(x:ℤ))‖/(n:ℝ) := by
  intro z
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < π := Real.pi_pos
  have hz : z^n = -1 := by
    unfold z
    rw [← Complex.exp_nat_mul,Complex.ofReal_div,Complex.ofReal_natCast]
    refine Eq.trans (congrArg Complex.exp ?_) Complex.exp_pi_mul_I
    have h : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  have hu : ‖z‖ = 1 := by simp [z,Complex.norm_exp]
  have hz' : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have ht (a : ℤ) (m : ℕ) : ∑ x ∈ range m, z^(a+(x:ℤ)) = z^a * ∑ x ∈ range m, z^x := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [zpow_add₀ hz',zpow_natCast]
  constructor
  · intro a
    rw [ht,two_mul,sum_range_add]
    simp only [pow_add,hz,← mul_sum]
    ring
  · intro a
    rw [ht,norm_mul,norm_zpow,hu,one_zpow,one_mul]
    have hb : ‖z-1‖ ≤ π/(n:ℝ) := by
      exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := π/(n:ℝ))).trans_eq
        (Real.norm_of_nonneg (div_pos hp hn').le)
    have hq : ‖∑ x ∈ range n, z^x‖ * ‖z-1‖ = 2 := by
      rw [← norm_mul,geom_sum_mul,hz,show (-1:ℂ)-1 = -2 by norm_num,norm_neg]
      norm_num
    have h := hq.symm.trans_le (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    rw [div_le_div_iff₀ hp hn']
    rwa [← mul_div_assoc,le_div_iff₀ hn'] at h

end NilpotentActions
end
