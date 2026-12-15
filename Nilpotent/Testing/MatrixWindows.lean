module

public import Nilpotent.Testing.ListApproximation

/-!
# Matrix windows
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- A box of rows indexed by horizontal offsets and vertical fibres. -/
def rowFibres (b : ℤ) (t : ℕ) (U : ℕ → Finset (M.Vertical (R := ℤ))) :
    Finset M.IncidenceRow :=
  (range t).biUnion fun j => (U j).image fun v => (b+j,v)

theorem rowFibres_sum (b : ℤ) (t : ℕ) (U : ℕ → Finset (M.Vertical (R := ℤ)))
    (f : M.IncidenceRow → ℂ) :
    ∑ r ∈ M.rowFibres b t U, f r = ∑ j ∈ range t, ∑ v ∈ U j, f (b+j,v) := by
  unfold rowFibres
  rw [sum_biUnion]
  · exact sum_congr rfl fun j _ => sum_image (fun v _ w _ h => congrArg Prod.snd h)
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro r hr hr'
    obtain ⟨v,_,rfl⟩ := mem_image.mp hr
    obtain ⟨w,_,he⟩ := mem_image.mp hr'
    apply hij
    have := congrArg Prod.fst he
    simp only [add_right_inj,Int.ofNat_inj] at this
    exact this.symm

theorem rowFibres_range (b : ℤ) (t : ℕ) (U : ℕ → Finset (M.Vertical (R := ℤ)))
    (r : M.IncidenceRow) (hr : r ∈ M.rowFibres b t U) :
    r.1-b ∈ Ico (0:ℤ) t := by
  obtain ⟨j,hj,hm⟩ := mem_biUnion.mp hr
  obtain ⟨v,_,rfl⟩ := mem_image.mp hm
  simp only [mem_range] at hj
  simp [hj]

/-- For a finite row set, only finitely many windows are needed. -/
theorem sampleWindow_cover {t : ℕ} (ht : 0 < t) (a b : ℤ) (R : Finset M.IncidenceRow) :
    ∃ W : Finset (M.Vertical (R := ℤ)), ∀ r ∈ R, r.1-b ∈ Ico (0:ℤ) t →
      ∃ m ∈ W, r ∈ M.sampleWindow t a b m := by
  classical
  let f (r : M.IncidenceRow) : M.Vertical (R := ℤ) :=
    if hr : r.1-b ∈ Ico (0:ℤ) t then (M.sampleWindow_partition ht a b r hr).exists.choose
    else 1
  refine ⟨R.image f,fun r hr h => ⟨f r,mem_image_of_mem f hr,?_⟩⟩
  rw [show f r = _ from dif_pos h]
  exact (M.sampleWindow_partition ht a b r h).exists.choose_spec

theorem sampleWindow_sum {t : ℕ} (ht : 0 < t) (a b : ℤ)
    (W : Finset (M.Vertical (R := ℤ))) (R : Finset M.IncidenceRow)
    (hR : ∀ r ∈ R, ∃ m ∈ W, r ∈ M.sampleWindow t a b m)
    (f : M.IncidenceRow → ℂ)
    (hf : ∀ r, r.1-b ∈ Ico (0:ℤ) t → r ∉ R → f r = 0) :
    ∑ r ∈ R, f r = ∑ m ∈ W, ∑ r ∈ M.sampleWindow t a b m, f r := by
  have hd : (W : Set _).PairwiseDisjoint (M.sampleWindow t a b) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro r hi hj
    exact hij ((M.sampleWindow_partition ht a b r ((M.mem_sampleWindow _ _ _ _ _).mp hi).1).unique hi hj)
  rw [← sum_biUnion hd]
  apply sum_subset (fun r h => mem_biUnion.mpr (hR r h))
  intro r hr h
  obtain ⟨m,_,hm⟩ := mem_biUnion.mp hr
  exact hf r ((M.mem_sampleWindow _ _ _ _ _).mp hm).1 h

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- The same incidence form written in the coordinates of the second matrix. -/
def rowTerm (P S : M.EntryKernel) (H : M.TestEntry) (e e' t : ℕ) (a b c : ℤ)
    (i l : ℕ) (r : M.IncidenceRow) : ℂ :=
  M.rowSign t e' b r * ((t:ℂ)⁻¹ *
    M.matrixTerm e a c H S (fun z x _ => P (x,z)) t r l i)

def fibreForm (P S : M.EntryKernel) (H : M.TestEntry) (e e' t : ℕ) (a b c : ℤ)
    (U : ℕ → ℕ → Finset (M.Vertical (R := ℤ))) : ℂ :=
  ∑ i ∈ range t, ∑ j ∈ range t, ∑ l ∈ range t, ∑ v ∈ U i j,
    M.rowTerm P S H e e' t a b c i l (b+j,v)

variable (P S : M.EntryKernel) (H : M.TestEntry) (e e' : ℕ) {t : ℕ} (a b c : ℤ)

theorem fibreForm_charts (ht : 0 < t) (U : ℕ → ℕ → Finset (M.Vertical (R := ℤ)))
    (W : Finset (M.Vertical (R := ℤ)))
    (hw : ∀ i ∈ range t, ∀ r ∈ M.rowFibres b t (U i), ∃ m ∈ W, r ∈ M.sampleWindow t a b m)
    (hz : ∀ i ∈ range t, ∀ l ∈ range t, ∀ r, r.1-b ∈ Ico (0:ℤ) t →
      r ∉ M.rowFibres b t (U i) → M.rowTerm P S H e e' t a b c i l r = 0) :
    M.fibreForm P S H e e' t a b c U =
      ∑ m ∈ W, M.matrixChartForm e e' a b c m H S (fun z x _ => P (x,z)) t := by
  unfold fibreForm
  calc
    _ = ∑ i ∈ range t, ∑ l ∈ range t, ∑ m ∈ W, ∑ r ∈ M.sampleWindow t a b m,
          M.rowTerm P S H e e' t a b c i l r := by
        refine sum_congr rfl fun i hi => ?_
        rw [sum_comm]
        refine sum_congr rfl fun l hl => ?_
        rw [← M.sampleWindow_sum ht a b W _ (hw i hi) _ (hz i hi l hl),M.rowFibres_sum]
    _ = _ := by
        simp_rw [show ∀ i, (∑ l ∈ range t, ∑ m ∈ W, ∑ r ∈ M.sampleWindow t a b m,
            M.rowTerm P S H e e' t a b c i l r) = ∑ m ∈ W, ∑ l ∈ range t,
            ∑ r ∈ M.sampleWindow t a b m, M.rowTerm P S H e e' t a b c i l r from
            fun _ => sum_comm]
        rw [sum_comm]
        refine sum_congr rfl fun m _ => ?_
        simp_rw [show ∀ i, (∑ l ∈ range t, ∑ r ∈ M.sampleWindow t a b m,
            M.rowTerm P S H e e' t a b c i l r) = ∑ r ∈ M.sampleWindow t a b m,
            ∑ l ∈ range t, M.rowTerm P S H e e' t a b c i l r from fun _ => sum_comm]
        rw [sum_comm]
        simp only [rowTerm,matrixChartForm,mul_sum]

def fromEntry (F : M.EntryKernel) : Kernel (M.Vertical (R := ℤ)) := fun x z u => F ((x,u),z)

def fromTest (T : M.TestEntry) : Kernel (M.Vertical (R := ℤ)) :=
  fun x y u => T x (y,M.verticalShift (x,y) u)

def forwardFibres (V : Finset (M.Vertical (R := ℤ))) (i j : ℕ) :=
  V.map (M.verticalShift (a+i,b+j)).toEmbedding

theorem wideForm_fibreForm (V : Finset (M.Vertical (R := ℤ))) :
    wideForm M.geometry V t (a,b,c) (M.fromEntry P) (M.fromTest H) (M.fromEntry S) =
    M.fibreForm P S H d 1 t a b c (M.forwardFibres a b V) := by
  unfold wideForm form fibreForm
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum,forwardFibres,sum_map]
  refine sum_congr rfl fun u _ => ?_
  simp only [geometry,fromEntry,fromTest,rowTerm,matrixTerm,rowSign,referenceRow,
    Equiv.coe_toEmbedding,Equiv.symm_apply_apply,add_sub_cancel_left,Int.toNat_natCast]
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- The first two indices in either order determine the third on a fixed plane. -/
def familyAxes (rev : Bool) (p : Triple) : ℤ × ℤ :=
  if rev then (p.2.2.1,p.2.1) else (p.2.1,p.2.2.1)

def familyColumn (γ : Origins) (L K : ℕ) (q : ℕ → ℤ) (k : ℕ) (ij : ℤ × ℤ) : ℤ :=
  γ.2.2+(q k-ij.1-ij.2)*scale L K k

theorem familyColumn_eq (γ : Origins) (L K : ℕ) (q : ℕ → ℤ) (rev : Bool) (p : Triple)
    (hq : p.2.1+p.2.2.1+p.2.2.2 = q p.1) :
    familyColumn γ L K q p.1 (familyAxes rev p) = (grid γ (scale L K p.1) p).2.2 := by
  unfold familyColumn grid
  rw [← hq]
  cases rev <;> simp only [familyAxes,Bool.false_eq_true,↓reduceIte] <;> ring

theorem familyAxes_inj (rev : Bool) {p r : Triple} (hk : p.1 = r.1)
    (h : p.2.1+p.2.2.1+p.2.2.2 = r.2.1+r.2.2.1+r.2.2.2)
    (he : familyAxes rev p = familyAxes rev r) : p = r := by
  rcases p with ⟨k,i,j,l⟩
  rcases r with ⟨k',i',j',l'⟩
  cases rev <;> simp [familyAxes] at he h hk ⊢ <;> omega

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def familyWindows (rev : Bool) (R : Finset Triple)
    (W : Triple → Finset (M.Vertical (R := ℤ))) (k : ℕ) : Finset M.OriginChartIndex :=
  (R.filter fun p => p.1 = k).biUnion fun p => (W p).image (Prod.mk (familyAxes rev p))

theorem familyWindows_sum (rev : Bool) (R : Finset Triple)
    (W : Triple → Finset (M.Vertical (R := ℤ))) (K : ℕ) (q : ℕ → ℤ)
    (hk : ∀ p ∈ R, p.1 ≤ K) (hq : ∀ p ∈ R, p.2.1+p.2.2.1+p.2.2.2 = q p.1)
    (f : ℕ → M.OriginChartIndex → ℝ) :
    (∑ p ∈ R, ∑ m ∈ W p, f p.1 (familyAxes rev p,m)) =
    ∑ k ∈ range (K+1), ∑ b ∈ M.familyWindows rev R W k, f k b := by
  have hmap : ∀ p ∈ R, p.1 ∈ range (K+1) := fun p hp =>
    mem_range.mpr (Nat.lt_succ_of_le (hk p hp))
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hmap]
  refine sum_congr rfl fun k _ => ?_
  rw [familyWindows,sum_biUnion]
  · refine sum_congr rfl fun p hp => ?_
    rw [sum_image (fun _ _ _ _ he => congrArg Prod.snd he),(mem_filter.mp hp).2]
  · intro p hp r hr hpr
    obtain ⟨hp,hpk⟩ := mem_filter.mp hp
    obtain ⟨hr,hrk⟩ := mem_filter.mp hr
    apply disjoint_left.mpr
    intro b hb hb'
    obtain ⟨m,_,rfl⟩ := mem_image.mp hb
    obtain ⟨n,_,he⟩ := mem_image.mp hb'
    refine hpr (familyAxes_inj rev (hpk.trans hrk.symm) ?_ (congrArg Prod.fst he.symm))
    rw [hq p hp,hq r hr,hpk,hrk]

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- Select the first or third index on the plane i+j+l=q. -/
def planeIndex (col : Bool) (q i j : ℤ) : ℤ := if col then q-i-j else i

theorem planeIndex_twice (col : Bool) (q i j : ℤ) :
    planeIndex col q (planeIndex col q i j) j = i := by
  cases col <;> simp [planeIndex] <;> ring

theorem index_parent {L n : ℕ} (hn : n < L) (i : ℤ) :
    (i*L+(n:ℤ))/(L:ℤ) = i := by
  rw [add_comm,Int.add_mul_ediv_right _ _ (by omega),Int.ediv_eq_zero_of_lt (by omega) (by omega),
    zero_add]

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) (q : ℕ → ℤ) {L K k : ℕ}

def chartSlot (col : Bool) (k : ℕ) (b : M.OriginChartIndex) : ℤ :=
  planeIndex col (q k) b.1.1 b.1.2

theorem gridColumnRow_index (hL : 2 ≤ L) (b : M.OriginChartIndex) (r : M.IncidenceRow)
    (h : r ∈ M.gridColumnRows γ L K k b) :
    (r.1-γ.2)/(scale L K k:ℤ) = b.1.2 := by
  have ht : 0 < scale L K k := pow_pos (by omega : 0 < L) _
  have hr := ((M.mem_sampleWindow _ _ _ _ _).mp h).1
  rw [← mem_tileInterval_iff ht,← tileInterval_offset,sub_sub]
  exact hr

theorem gridColumnRow_unique (hL : 2 ≤ L) (col : Bool) (b c : M.OriginChartIndex)
    (r : M.IncidenceRow) (hb : r ∈ M.gridColumnRows γ L K k b)
    (hc : r ∈ M.gridColumnRows γ L K k c) (he : M.chartSlot q col k b = M.chartSlot q col k c) :
    b = c := by
  obtain ⟨⟨i,j⟩,m⟩ := b
  obtain ⟨⟨u,v⟩,n⟩ := c
  have hj : j = v := (M.gridColumnRow_index γ hL _ r hb).symm.trans
    (M.gridColumnRow_index γ hL _ r hc)
  subst v
  have hi : i = u := by
    change planeIndex col (q k) i j = planeIndex col (q k) u j at he
    simpa only [planeIndex_twice] using congrArg (fun z => planeIndex col (q k) z j) he
  subst u
  have ht : 0 < scale L K k := pow_pos (by omega : 0 < L) _
  have hm : m = n := (M.sampleWindow_partition ht (γ.1+i*scale L K k) (γ.2+j*scale L K k)
    r ((M.mem_sampleWindow _ _ _ _ _).mp hb).1).unique hb hc
  rw [hm]

theorem exists_childSlot (hL : 2 ≤ L) (col : Bool) (k : ℕ) (b : M.OriginChartIndex)
    (r : M.IncidenceRow) (n : ℕ) :
    ∃ c : M.OriginChartIndex, r ∈ M.gridColumnRows γ L K (k+1) c ∧
      M.chartSlot q col (k+1) c = M.chartSlot q col k b*L+(n:ℤ) := by
  let t := scale L K (k+1)
  have ht : 0 < t := pow_pos (by omega : 0 < L) _
  let j := (r.1-γ.2)/(t:ℤ)
  let i := planeIndex col (q (k+1)) (M.chartSlot q col k b*L+(n:ℤ)) j
  have hy : r.1-(γ.2+j*t) ∈ Ico (0:ℤ) t := by
    rw [← sub_sub,tileInterval_offset,mem_tileInterval_iff ht]
  obtain ⟨m,hm,_⟩ := M.sampleWindow_partition ht (γ.1+i*t) (γ.2+j*t) r hy
  refine ⟨((i,j),m),hm,?_⟩
  exact planeIndex_twice col _ _ _

abbrev PlacementInput := ((Σ _ : M.OriginChartIndex, M.IncidenceRow) × ℕ)

def childSlot (hL : 2 ≤ L) (K : ℕ) (col : Bool) (k : ℕ) (p : M.PlacementInput) :
    Σ _ : M.OriginChartIndex, M.IncidenceRow :=
  ⟨(M.exists_childSlot γ q (K := K) hL col k p.1.1 p.1.2 p.2).choose,p.1.2⟩

theorem childSlot_spec (hL : 2 ≤ L) (K : ℕ) (col : Bool) (k : ℕ) (p : M.PlacementInput) :
    p.1.2 ∈ M.gridColumnRows γ L K (k+1) (M.childSlot γ q hL K col k p).1 ∧
    M.chartSlot q col (k+1) (M.childSlot γ q hL K col k p).1 =
      M.chartSlot q col k p.1.1*L+(p.2:ℤ) :=
  (M.exists_childSlot γ q (K := K) hL col k p.1.1 p.1.2 p.2).choose_spec

theorem childSlot_inj (hL : 2 ≤ L) (K : ℕ) (col : Bool) (k : ℕ)
    (V : Finset M.OriginChartIndex) :
    Set.InjOn (M.childSlot γ q hL K col k) ↑(columnRows V (M.gridColumnRows γ L K k) ×ˢ range L) := by
  rintro ⟨⟨b,r⟩,n⟩ hp ⟨⟨c,s⟩,m⟩ ht he
  simp only [mem_coe,mem_product,columnRows,mem_sigma,mem_range] at hp ht
  have hr : r = s := congrArg (fun z => z.2) he
  subst s
  have hs := ((M.childSlot_spec γ q hL K col k (⟨b,r⟩,n)).2.symm.trans
    (congrArg (fun z => M.chartSlot q col (k+1) z.1) he)).trans
    (M.childSlot_spec γ q hL K col k (⟨c,r⟩,m)).2
  have hbc := congrArg (fun z : ℤ => z / (L:ℤ)) hs
  dsimp only at hbc hs
  rw [index_parent hp.2,index_parent ht.2] at hbc
  have hb := M.gridColumnRow_unique γ q hL col b c r hp.1.2 ht.1.2 hbc
  subst c
  simp only [add_right_inj,Int.ofNat_inj] at hs
  rw [hs]

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : Origins) (q : ℕ → ℤ) {L K k : ℕ}

def matrixGrid (γ : Origins) : ℤ × ℤ := (γ.1,γ.2.1)

def gridC (L K k : ℕ) (b : M.OriginChartIndex) :=
  familyColumn γ L K q k b.1

def parentEnd (L K : ℕ) (col : Bool) (k : ℕ) (b : M.OriginChartIndex) : ℤ :=
  if k = 0 then
    if col then γ.1+b.1.1*scale L K k else M.gridC γ q L K k b
  else
    (if col then γ.1 else γ.2.2) +
      (q (k-1)-M.chartSlot q col k b / L - b.1.2 / L)*scale L K (k-1)

theorem childSlot_parent (hL : 2 ≤ L) (hk : k ≤ K) (col : Bool) (p : M.PlacementInput)
    (hr : p.1.2 ∈ M.gridColumnRows (matrixGrid γ) L K k p.1.1) (hn : p.2 < L) :
    let b := (M.childSlot (matrixGrid γ) q hL K col k p).1
    M.parentEnd γ q L K col (k+1) b =
      if col then γ.1+p.1.1.1.1*scale L K k else M.gridC γ q L K k p.1.1 := by
  intro b
  obtain ⟨hr',he⟩ := M.childSlot_spec (matrixGrid γ) q hL K col k p
  have hj : b.1.2 / (L:ℤ) = p.1.1.1.2 := by
    rw [← M.gridColumnRow_index (matrixGrid γ) hL b _ hr',
      ← M.gridColumnRow_index (matrixGrid γ) hL _ _ hr,scale_final_step hk,Nat.cast_mul,
      mul_comm (L:ℤ),Int.ediv_ediv_of_nonneg (by positivity)]
  simp only [parentEnd,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,hj]
  rw [he,index_parent hn]
  cases col <;> simp [gridC,familyColumn,chartSlot,planeIndex] <;> ring_nf <;> simp

variable (hL : 2 ≤ L) (K : ℕ)
variable (U : ℕ → Finset M.OriginChartIndex)

def closedCharts : ℕ → Finset M.OriginChartIndex
  | 0 => U 0
  | k+1 => U (k+1) ∪ (univ : Finset Bool).biUnion fun col =>
    ((columnRows (closedCharts k) (M.gridColumnRows (matrixGrid γ) L K k)) ×ˢ range L).image
      fun p => (M.childSlot (matrixGrid γ) q hL K col k p).1

theorem closedCharts_subset (k : ℕ) : U k ⊆ M.closedCharts γ q hL K U k := by
  cases k with
  | zero => exact Subset.rfl
  | succ k =>
    rw [closedCharts]
    exact subset_union_left

theorem closedCharts_next (col : Bool) (k : ℕ) (p : M.PlacementInput)
    (hp : p ∈ columnRows (M.closedCharts γ q hL K U k)
      (M.gridColumnRows (matrixGrid γ) L K k) ×ˢ range L) :
    M.childSlot (matrixGrid γ) q hL K col k p ∈
      columnRows (M.closedCharts γ q hL K U (k+1)) (M.gridColumnRows (matrixGrid γ) L K (k+1)) := by
  rw [columnRows,mem_sigma,closedCharts]
  refine ⟨mem_union_right _ (mem_biUnion.mpr ⟨col,mem_univ _,?_⟩),
    (M.childSlot_spec (matrixGrid γ) q hL K col k p).1⟩
  exact mem_image_of_mem _ hp

def leftChartPlace (hk : k ≤ K) :
    M.LeftPlacement (matrixGrid γ) (M.closedCharts γ q hL K U)
      (M.gridC γ q L K) (M.parentEnd γ q L K false) L K k where
  next := M.childSlot (matrixGrid γ) q hL K false k
  mem := M.closedCharts_next γ q hL K U false k
  inj := M.childSlot_inj (matrixGrid γ) q hL K false k _
  align := by
    intro p hp
    simp only [mem_product,columnRows,mem_sigma,mem_range] at hp
    refine ⟨rfl,?_,M.childSlot_parent γ q hL hk false p hp.1.2 hp.2⟩
    have he := (M.childSlot_spec (matrixGrid γ) q hL K false k p).2
    simp only [chartSlot,planeIndex,Bool.false_eq_true,↓reduceIte] at he
    rw [he,scale_final_step hk]
    push_cast
    ring

def columnChartPlace (hk : k ≤ K) :
    M.ColumnPlacement (matrixGrid γ) (M.closedCharts γ q hL K U)
      (M.gridC γ q L K) (M.parentEnd γ q L K true) L K k where
  next := M.childSlot (matrixGrid γ) q hL K true k
  mem := M.closedCharts_next γ q hL K U true k
  inj := M.childSlot_inj (matrixGrid γ) q hL K true k _
  align := by
    intro p hp
    simp only [mem_product,columnRows,mem_sigma,mem_range] at hp
    refine ⟨rfl,?_,M.childSlot_parent γ q hL hk true p hp.1.2 hp.2⟩
    have he := (M.childSlot_spec (matrixGrid γ) q hL K true k p).2
    simp only [chartSlot,planeIndex,↓reduceIte] at he
    unfold gridC familyColumn
    rw [he,scale_final_step hk]
    push_cast
    ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : Origins) (q : ℕ → ℤ) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
variable (H C : ℕ → M.TestEntry) (F G : M.EntryKernel) (σ τ : ℝ) (e e' : ℕ)

set_option maxHeartbeats 1000000 in
theorem family_matrix_charge (rev : Bool) (R : Finset Triple) (value : Triple → ℂ)
    (hk : ∀ p ∈ R, p.1 ≤ K) (hq : ∀ p ∈ R, p.2.1+p.2.2.1+p.2.2.2 = q p.1)
    (hv : ∀ p ∈ R, ∃ W : Finset (M.Vertical (R := ℤ)),
      let k := p.1
      let t := scale L K k
      let ij := familyAxes rev p
      ‖value p‖ = ‖∑ m ∈ W, M.matrixChartForm e e' (γ.1+ij.1*t) (γ.2.1+ij.2*t)
        (grid γ t p).2.2 m (H (k+1)-C (k+1)) (M.truncateLevels .S hL K G τ (k+1))
        (fun z x _ => M.tileBand .P hL K F σ (k+1) (x,z)) t‖) :
    ∃ U : ℕ → Finset M.OriginChartIndex, (∑ p ∈ R, ‖value p‖) ≤
      M.matrixBandCost (matrixGrid γ) hL H C (M.closedCharts γ q hL K U)
        (M.gridC γ q L K) G τ K F σ e e' := by
  choose! W hw using hv
  let U := M.familyWindows rev R W
  let f (k : ℕ) (b : M.OriginChartIndex) :=
    ‖M.bandChart (matrixGrid γ) H C (M.gridC γ q L K)
      (M.tileBand .P hL K F σ) e e' L K k b (M.truncateLevels .S hL K G τ)‖
  refine ⟨U,?_⟩
  calc
    _ ≤ ∑ p ∈ R, ∑ m ∈ W p, f p.1 (familyAxes rev p,m) := by
      refine sum_le_sum fun p hp => ?_
      rw [hw p hp]
      refine (norm_sum_le _ _).trans ?_
      refine sum_le_sum fun m _ => ?_
      dsimp only [f,bandChart,matrixGrid,gridC]
      rw [familyColumn_eq γ L K q rev p (hq p hp)]
    _ = ∑ k ∈ range (K+1), ∑ b ∈ U k, f k b :=
      M.familyWindows_sum rev R W K q hk hq f
    _ ≤ _ := sum_le_sum fun k _ =>
      sum_le_sum_of_subset_of_nonneg (M.closedCharts_subset γ q hL K U k)
        (fun _ _ _ => norm_nonneg _)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

theorem sign_star (e t i : ℕ) : star (sign e t i) = sign e t i := by
  simp only [sign,star_prod,star_pow,star_neg,star_one]

variable (P S : M.EntryKernel) (H : M.TestEntry) {t : ℕ} (a b c : ℤ)

set_option maxHeartbeats 800000 in
theorem exchange_rowTerm (i j l : ℕ) (u : M.Vertical (R := ℤ)) :
    star (M.rowTerm P S H d 1 t a b c i l (b+j,M.verticalShift (a+i,b+j) u)) =
      M.swapAxes.rowTerm (M.exchangeKernel S) (M.exchangeKernel P) (M.exchangeTest H)
        1 d t b a c j l (a+i,M.exchangeVertical u) := by
  have h := M.exchange_summand P S H (a+i) (c+l) (b+j,M.verticalShift (a+i,b+j) u)
  have hr : M.referenceRow (a+i) (b+j,M.verticalShift (a+i,b+j) u) = (a+i,u) := by
    simp [referenceRow]
  have he : M.exchangeRow (a+i,u) = (a+i,M.exchangeVertical u) := rfl
  dsimp only at h
  rw [hr,he] at h
  simp only [rowTerm,rowSign,matrixTerm,add_sub_cancel_left,Int.toNat_natCast,hr]
  rw [← mul_assoc (star (M.exchangeKernel S _)),h]
  simp only [star_mul,star_inv₀,star_natCast,star_star,sign_star]
  ring

theorem wideForm_reverse (V : Finset (M.Vertical (R := ℤ))) :
    star (wideForm M.geometry V t (a,b,c) (M.fromEntry P) (M.fromTest H) (M.fromEntry S)) =
    M.swapAxes.fibreForm (M.exchangeKernel S) (M.exchangeKernel P) (M.exchangeTest H)
      1 d t b a c (fun _ _ => V.map M.exchangeVertical.toEmbedding) := by
  rw [M.wideForm_fibreForm]
  simp only [fibreForm,star_sum,forwardFibres,sum_map,Equiv.coe_toEmbedding]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun l _ => sum_congr rfl fun u _ => M.exchange_rowTerm P S H a b c i j l u

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

theorem cover_fibres {t : ℕ} (ht : 0 < t) (a b : ℤ)
    (U : ℕ → ℕ → Finset (M.Vertical (R := ℤ))) :
    ∃ W : Finset (M.Vertical (R := ℤ)), ∀ i ∈ range t, ∀ r ∈ M.rowFibres b t (U i),
      ∃ m ∈ W, r ∈ M.sampleWindow t a b m := by
  obtain ⟨W,hw⟩ := M.sampleWindow_cover ht a b ((range t).biUnion fun i => M.rowFibres b t (U i))
  exact ⟨W,fun i hi r hr => hw r (mem_biUnion.mpr ⟨i,hi,hr⟩) (M.rowFibres_range b t _ r hr)⟩

variable (P S : M.EntryKernel) (H : M.TestEntry) {t : ℕ} (a b c : ℤ)
variable (V : Finset (M.Vertical (R := ℤ)))

def EntryVerticalSupport (F : M.EntryKernel) : Prop :=
  ∀ x z u, u ∉ V → F ((x,u),z) = 0

theorem forward_charts (ht : 0 < t) (hp : M.EntryVerticalSupport V P) :
    ∃ W : Finset (M.Vertical (R := ℤ)),
    wideForm M.geometry V t (a,b,c) (M.fromEntry P) (M.fromTest H) (M.fromEntry S) =
      ∑ m ∈ W, M.matrixChartForm d 1 a b c m H S (fun z x _ => P (x,z)) t := by
  obtain ⟨W,hw⟩ := M.cover_fibres ht a b (M.forwardFibres a b V)
  refine ⟨W,(M.wideForm_fibreForm P S H a b c V).trans
    (M.fibreForm_charts P S H d 1 a b c ht _ W hw ?_)⟩
  intro i _ l _ r hr hn
  have hu : (M.verticalShift (a+i,r.1)).symm r.2 ∉ V := by
    intro h
    apply hn
    let j := (r.1-b).toNat
    rw [mem_Ico] at hr
    have hj : b+(j:ℤ) = r.1 := by unfold j; omega
    refine mem_biUnion.mpr ⟨j,mem_range.mpr (by unfold j; omega),?_⟩
    refine mem_image.mpr ⟨r.2,?_,by rw [hj]⟩
    rw [forwardFibres,hj,mem_map_equiv]
    exact h
  simp only [rowTerm,matrixTerm,referenceRow,hp _ _ _ hu,star_zero,zero_mul,mul_zero]

theorem reverse_charts (ht : 0 < t) (hp : M.EntryVerticalSupport V P) :
    ∃ W : Finset (M.swapAxes.Vertical (R := ℤ)),
    star (wideForm M.geometry V t (a,b,c) (M.fromEntry P) (M.fromTest H) (M.fromEntry S)) =
      ∑ m ∈ W, M.swapAxes.matrixChartForm 1 d b a c m (M.exchangeTest H)
        (M.exchangeKernel P) (fun z x _ => M.exchangeKernel S (x,z)) t := by
  obtain ⟨W,hw⟩ := M.swapAxes.cover_fibres ht b a (fun _ _ => V.map M.exchangeVertical.toEmbedding)
  refine ⟨W,(M.wideForm_reverse P S H a b c V).trans
    (M.swapAxes.fibreForm_charts _ _ _ 1 d b a c ht _ W hw ?_)⟩
  intro i _ l _ r hr hn
  have hu : M.exchangeVertical.symm r.2 ∉ V := by
    intro h
    apply hn
    let j := (r.1-a).toNat
    rw [mem_Ico] at hr
    have hj : a+(j:ℤ) = r.1 := by unfold j; omega
    refine mem_biUnion.mpr ⟨j,mem_range.mpr (by unfold j; omega),?_⟩
    exact mem_image.mpr ⟨r.2,mem_map_equiv.mpr h,by rw [hj]⟩
  have he : M.exchangeKernel P (r,c+l) = 0 := hp _ _ _ hu
  simp only [rowTerm,matrixTerm,he,mul_zero]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- Both choices of right singular basis are made by the spectral theorem on the
same endomorphism. Repeated eigenvalues therefore require no choice of matching. -/
theorem singularData_gram (A : E →ₗ[ℂ] F) (B : E →ₗ[ℂ] G)
    (h : A.adjoint ∘ₗ A = B.adjoint ∘ₗ B) :
    singularInputBasis A = singularInputBasis B ∧
    ∀ i : SingularIndex E, A.singularValues i = B.singularValues i := by
  have aux (U V : Module.End ℂ E) (hU : U.IsSymmetric) (hV : V.IsSymmetric)
      (he : U = V) :
      hU.eigenvectorBasis rfl = hV.eigenvectorBasis rfl ∧
      hU.eigenvalues rfl = hV.eigenvalues rfl := by
    subst V
    exact ⟨rfl,rfl⟩
  obtain ⟨hb,hv⟩ := aux _ _ A.isSymmetric_adjoint_comp_self B.isSymmetric_adjoint_comp_self h
  refine ⟨hb,fun i => ?_⟩
  rw [A.singularValues_fin rfl i,B.singularValues_fin rfl i,hv]

variable {R S Z : Type*} [Fintype R] [Fintype S] [Fintype Z]
  [DecidableEq R] [DecidableEq S] [DecidableEq Z]

theorem reindexRows_gram (P : Matrix R Z ℂ) (e : S ≃ R) :
    (P.submatrix e id).toEuclideanLin.adjoint ∘ₗ (P.submatrix e id).toEuclideanLin =
      P.toEuclideanLin.adjoint ∘ₗ P.toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← Matrix.toLpLin_mul_same,← Matrix.toLpLin_mul_same,
      Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]

theorem reindexRows_apply (P : Matrix R Z ℂ) (e : S ≃ R)
    (x : EuclideanSpace ℂ Z) (r : S) :
    (P.submatrix e id).toEuclideanLin x r = P.toEuclideanLin x (e r) := rfl

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

def singularCut (A : E →ₗ[ℂ] F) (s σ : ℝ) : Finset (PositiveSingularIndex A) :=
  univ.filter (fun i => A.singularValues i.val / s ≤ σ)

private theorem same_subtype {ι : Type*} (p q : ι → Prop) (h : ∀ i, p i ↔ q i) :
    ∃ d : Subtype p ≃ Subtype q, ∀ i, (d i).val = i.val :=
  ⟨Equiv.subtypeEquiv (Equiv.refl _) h,fun _ => rfl⟩

theorem singularCut_eq (A : E →ₗ[ℂ] F) (B : E →ₗ[ℂ] G)
    (h : A.adjoint ∘ₗ A = B.adjoint ∘ₗ B)
    (u : F →ₗ[ℂ] ℂ) (v : G →ₗ[ℂ] ℂ) (hu : ∀ x, u (A x) = v (B x))
    (x : E) (s σ : ℝ) :
    u (singularPart A (singularCut A s σ) x) =
    v (singularPart B (singularCut B s σ) x) := by
  obtain ⟨hb,hv⟩ := singularData_gram A B h
  obtain ⟨d,hd⟩ := same_subtype (fun i : SingularIndex E => 0 < A.singularValues i)
    (fun i => 0 < B.singularValues i) (fun i => by rw [hv])
  rw [singularPart_apply,singularPart_apply,map_sum,map_sum]
  refine Finset.sum_equiv d ?_ ?_
  · intro i
    simp only [singularCut,mem_filter,mem_univ,true_and,hd,hv]
  · intro i _
    simp only [singularOutput,map_smul,hd,hv,hb,hu]

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

variable {R S Z : Type*} [Fintype R] [Fintype S] [Fintype Z]
  [DecidableEq R] [DecidableEq S] [DecidableEq Z]

theorem truncateTile_apply_cut (P : Matrix R Z ℂ) (σ : ℝ) (x : EuclideanSpace ℂ Z) :
    (truncateTile P σ).toEuclideanLin x =
      singularPart P.toEuclideanLin (singularCut P.toEuclideanLin (tileRoot R Z) σ) x :=
  DFunLike.congr_fun (singularSubmatrix_apply P (retainedSingular P σ)) x

theorem truncateTile_reindexRows (P : Matrix R Z ℂ) (e : S ≃ R) (σ : ℝ) :
    truncateTile (P.submatrix e id) σ = (truncateTile P σ).submatrix e id := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  ext1 r
  rw [reindexRows_apply,truncateTile_apply_cut,truncateTile_apply_cut]
  have ht : tileRoot S Z = tileRoot R Z := by
    rw [tileRoot,tileRoot,Fintype.card_congr e]
  rw [ht]
  let u : EuclideanSpace ℂ S →ₗ[ℂ] ℂ := PiLp.projₗ 2 (fun _ : S => ℂ) r
  let v : EuclideanSpace ℂ R →ₗ[ℂ] ℂ := PiLp.projₗ 2 (fun _ : R => ℂ) (e r)
  exact singularCut_eq (P.submatrix e id).toEuclideanLin P.toEuclideanLin
    (reindexRows_gram P e) u v (fun y => reindexRows_apply P e y r) x (tileRoot R Z) σ

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

def oppositeTileSide : ProductTileSide → ProductTileSide
  | .P => .S
  | .S => .P

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

def exchangeTile (i : M.ProductTileIndex) : M.swapAxes.ProductTileIndex :=
  ⟨i.row,i.col,M.exchangeVertical i.vertical⟩

set_option maxHeartbeats 1200000 in
theorem exchange_tileRows (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) (r : M.IncidenceRow) :
    M.exchangeRow r ∈ M.swapAxes.productTileRows (oppositeTileSide side) s (M.exchangeTile i) ↔
    r ∈ M.productTileRows side s i := by
  rw [M.mem_productTileRows,M.swapAxes.mem_productTileRows,M.mem_verticalGridBox hs,
    M.swapAxes.mem_verticalGridBox hs]
  cases side <;> rfl

def exchangeTileRows (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) :
    M.productTileRows side s i ≃
      M.swapAxes.productTileRows (oppositeTileSide side) s (M.exchangeTile i) :=
  Equiv.subtypeEquiv M.exchangeRow (fun r => (M.exchange_tileRows side hs i r).symm)

theorem exchange_tileMatrix (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) (F : M.EntryKernel) :
    M.swapAxes.tileMatrix (oppositeTileSide side) s (M.exchangeTile i) (M.exchangeKernel F) =
    (M.tileMatrix side s i F).submatrix (M.exchangeTileRows side hs i).symm id := rfl

set_option maxHeartbeats 1200000 in
theorem exchange_truncateLayer (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (F : M.EntryKernel) (σ : ℝ) :
    M.exchangeKernel (M.truncateLayer side hs F σ) =
      M.swapAxes.truncateLayer (oppositeTileSide side) hs (M.exchangeKernel F) σ := by
  funext p
  obtain ⟨r,z⟩ := p
  obtain ⟨i,hi,_⟩ := M.productTile_partition side hs (M.exchangeRow.symm r) z
  have hr := (mem_product.mp hi).1
  have hz := (mem_product.mp hi).2
  have hr' := (M.exchange_tileRows side hs i _).mpr hr
  rw [Equiv.apply_symm_apply] at hr'
  have h := M.swapAxes.tileMatrix_truncateLayer (oppositeTileSide side) hs (M.exchangeTile i)
    (M.exchangeKernel F) σ
  have he := truncateTile_reindexRows (M.tileMatrix side s i F)
    (M.exchangeTileRows side hs i).symm σ
  rw [← M.tileMatrix_truncateLayer side hs] at he
  have h' := h.trans he
  exact congrArg (fun A => A ⟨r,hr'⟩ ⟨z,hz⟩) h'.symm

theorem exchange_truncateLevels (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L)
    (K : ℕ) (F : M.EntryKernel) (σ : ℝ) (k : ℕ) :
    M.exchangeKernel (M.truncateLevels side hL K F σ k) =
      M.swapAxes.truncateLevels (oppositeTileSide side) hL K (M.exchangeKernel F) σ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [truncateLevels,truncateLevels,exchange_truncateLayer,ih]

theorem exchange_tileBand (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L)
    (K : ℕ) (F : M.EntryKernel) (σ : ℝ) (k : ℕ) :
    M.exchangeKernel (M.tileBand side hL K F σ k) =
      M.swapAxes.tileBand (oppositeTileSide side) hL K (M.exchangeKernel F) σ k := by
  rw [tileBand,tileBand,← M.exchange_truncateLevels,← M.exchange_truncateLevels]
  rfl

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

def planeCap (L C : ℕ) := C*(L+1)+2*L+1

theorem planeCap_one (L C : ℕ) : 1 ≤ planeCap L C := by
  unfold planeCap
  omega

def PlaneAllowed (γ : Origins) (L K C : ℕ) (q : ℕ → ℤ) : Prop :=
  ∀ k ≤ K+1, q k ∈ allowedFamilyIndices C (scale L K k) γ

theorem plane_parent_bound {γ : Origins} {L K C k : ℕ} {q : ℕ → ℤ}
    (hL : 2 ≤ L) (hq : PlaneAllowed γ L K C q) (hk : k ≤ K) (i j : ℤ) :
    let t := scale L K (k+1)
    |(q k-i/L-j/L)*(scale L K k:ℤ) - (q (k+1)-i-j)*t| ≤ (planeCap L C:ℤ)*t := by
  intro t
  have hl : 0 < (L:ℤ) := by omega
  have ht (a : ℕ) : 0 < scale L K a := pow_pos (by omega : 0 < L) _
  have hp := (mem_allowedFamilyIndices (ht k) γ _).mp (hq k (by omega))
  have hc := (mem_allowedFamilyIndices (ht (k+1)) γ _).mp (hq (k+1) (by omega))
  rw [scale_final_step hk,Nat.cast_mul] at hp ⊢
  rw [abs_le] at hp hc ⊢
  have hi := Int.emod_add_ediv_mul i L
  have hj := Int.emod_add_ediv_mul j L
  have h₁ := Int.emod_nonneg i hl.ne'
  have h₂ := Int.emod_nonneg j hl.ne'
  have h₃ := Int.emod_lt_of_pos i hl
  have h₄ := Int.emod_lt_of_pos j hl
  have hd : 0 ≤ i+j-i/L*L-j/L*L := by omega
  have hu : i+j-i/L*L-j/L*L ≤ 2*(L:ℤ) := by omega
  have ht' : 0 ≤ (t:ℤ) := by positivity
  have hd' := mul_nonneg hd ht'
  have hu' := mul_le_mul_of_nonneg_right hu ht'
  unfold planeCap
  push_cast
  dsimp [t] at *
  constructor <;> linarith only [hp.1,hp.2,hc.1,hc.2,ht',hd',hu']

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable {γ : Origins} {L K C k : ℕ} {q : ℕ → ℤ}

theorem plane_origin (hL : 2 ≤ L) (hq : PlaneAllowed γ L K C q) (hk : k ≤ K+1)
    (b : M.OriginChartIndex) :
    let t := scale L K k
    |γ.1+b.1.1*t+(γ.2.1+b.1.2*t)+M.gridC γ q L K k b| ≤ (planeCap L C:ℤ)*t := by
  intro t
  have ht : 0 < t := pow_pos (by omega : 0 < L) _
  have h := (mem_allowedFamilyIndices ht γ _).mp (hq k hk)
  have hc : C ≤ planeCap L C := by unfold planeCap; rw [Nat.mul_add,Nat.mul_one]; omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hc) (by positivity : 0 ≤ (t:ℤ)))
  convert h using 2
  unfold gridC familyColumn
  dsimp [t]
  ring

theorem plane_parent (hL : 2 ≤ L) (hq : PlaneAllowed γ L K C q) (hk : k ≤ K+1)
    (b : M.OriginChartIndex) (col : Bool) :
    let t := scale L K k
    |M.parentEnd γ q L K col k b -
      (if col then γ.1+b.1.1*t else M.gridC γ q L K k b)| ≤ (planeCap L C:ℤ)*t := by
  cases k with
  | zero => simp [parentEnd]; positivity
  | succ k =>
    have h := plane_parent_bound hL hq (show k ≤ K by omega) (M.chartSlot q col (k+1) b) b.1.2
    dsimp only [parentEnd,Nat.add_sub_cancel,Nat.succ_ne_zero,↓reduceIte]
    refine le_trans (le_of_eq ?_) h
    apply congrArg (abs : ℤ → ℤ)
    cases col <;> simp [chartSlot,planeIndex,gridC,familyColumn]
    ring_nf
    simp

theorem plane_window (hL : 2 ≤ L) (hq : PlaneAllowed γ L K C q) (hk : k ≤ K+1)
    (b : M.OriginChartIndex) :
    M.WindowOffsets (matrixGrid γ) L K (planeCap L C)
      (M.gridC γ q L K) (M.parentEnd γ q L K false) (k,b) :=
  ⟨M.plane_origin hL hq hk b,M.plane_parent hL hq hk b false⟩

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]

/-- At the bottom of a spatial tree there is one extra frozen reading.
Project the last tested cell to the two endpoints of its single selected edge. -/
theorem residual_single_edge {n : ℕ} {F : M.TestEntry} {A : ℝ}
    (hF : M.CellResidual n F A) : M.CellResidual 0 F (2^n*A) := by
  intro p X Y _ _ _ x y hx hy
  obtain ⟨e,he⟩ := card_eq_one.mp (show (M.latticeCellFinset 0 p).card = 1 by
    simp [M.card_latticeCellFinset])
  let q := M.digitAddress n e
  have heq : e ∈ M.latticeCellFinset n q :=
    (M.mem_latticeCellFinset _ _ _).mpr ((M.digitAddress_eq_iff _ _ _).mp rfl)
  let a : X → ℂ := fun i => if M.incidenceRowX e = x i then (2:ℂ)^n else 0
  let b : Y → ℂ := fun j => if M.incidenceRowY e = y j then 1 else 0
  let T := M.incidenceWindow (M.latticeCellFinset n q) (M.chartTest F) ((2:ℝ)^n) x y
  have h : M.incidenceWindow (M.latticeCellFinset 0 p) (M.chartTest F) ((2:ℝ)^0) x y =
      vertexWeighted a b T := by
    rw [he]
    ext i j
    change M.incidenceEntry {e} _ _ _ _ = a i * M.incidenceEntry _ _ _ (x i) (y j) * b j
    by_cases hi : M.incidenceRowX e = x i
    · by_cases hj : M.incidenceRowY e = y j
      · rw [← hi,← hj,M.incidenceEntry_eq_nonzero_slot _ _ _ heq]
        simp [a,b,hi,hj,incidenceEntry]
        field_simp
      · simp [a,b,hj,incidenceEntry]
    · simp [a,b,hi,incidenceEntry]
  have ha (i) : ‖a i‖ ≤ (2:ℝ)^n := by
    unfold a
    split
    · simp
    · simp
  have hb (j) : ‖b j‖ ≤ (1:ℝ) := by unfold b; split <;> simp
  rw [h]
  refine (vertexWeighted_norm a b T (by positivity) (by positivity) ha hb).trans ?_
  rw [mul_one]
  exact mul_le_mul_of_nonneg_left (hF q x y hx hy) (by positivity)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

theorem columnScale_probability (t : ℕ) (a b c : ℤ) (m : M.Vertical (R := ℤ)) (F : M.EntryKernel) :
    tileCountingNorm (entryMatrix (M.sampleWindow t a b m) (Ico c (c+t)) (M.columnScale t • F)) =
    tileProbabilityNorm (entryMatrix (M.sampleWindow t a b m) (Ico c (c+t)) F) := by
  have he : entryMatrix (M.sampleWindow t a b m) (Ico c (c+t)) (M.columnScale t • F) =
      weightedKernelMatrix (fun _ => (Fintype.card (M.sampleWindow t a b m) : ℝ)⁻¹)
        (fun _ => (Fintype.card (Ico c (c+t)) : ℝ)⁻¹)
        (entryMatrix (M.sampleWindow t a b m) (Ico c (c+t)) F) := by
    ext r z
    simp only [entryMatrix,Matrix.of_apply,Pi.smul_apply,smul_eq_mul,columnScale,
      weightedKernelMatrix,weightRoot,Fintype.card_coe,M.sampleWindow_card,Int.card_Ico,
      add_sub_cancel_left,Int.toNat_natCast,Nat.cast_pow,Complex.ofReal_mul]
    ring
  rw [he]
  rfl

def companionConstant (L P : ℕ) : ℝ :=
  2*(|M.productWindowNormConstant (M.sampleBaseRadius P) 1| +
    |M.productWindowNormConstant (M.sampleBaseRadius P) (1/(L:ℝ)^M.homogeneousDimension)|)

theorem companionConstant_nonneg (L P : ℕ) : 0 ≤ M.companionConstant L P := by
  unfold companionConstant
  positivity

theorem companion_column {L K k P : ℕ} (hL : 2 ≤ L) (hk : k ≤ K+1) (hP : 1 ≤ P)
    (G : M.EntryKernel) {τ σ : ℝ} (hτ : 0 ≤ τ) (hts : τ ≤ 2*σ)
    (a b c : ℤ) (m : M.Vertical (R := ℤ))
    (hg : |a+b+c| ≤ (P:ℤ)*scale L K k) (old : Bool) (ho : old = true → k ≠ 0) :
    let t := scale L K k
    tileCountingNorm (entryMatrix (M.sampleWindow t a b m) (Ico c (c+t))
      (M.columnKernel hL K G τ k old)) ≤ M.companionConstant L P*σ := by
  intro t
  have ht : 0 < t := pow_pos (by omega : 0 < L) _
  have hr := M.sampleBaseRadius_nonneg P
  have hw : ∀ p ∈ M.sampleWindow t a b m ×ˢ Ico c (c+t),
      M.gaugeDist (M.matrixPoint .S p) (M.latticeReal (M.sampleAnchor t a b m)) ≤
        M.sampleBaseRadius P*t := by
    rintro ⟨r,z⟩ hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    apply M.sampleWindow_S ht hP hg h₁
    apply sample_offset_le hP
    rw [mem_Ico] at h₂ ⊢
    omega
  have hv : 1*(t:ℝ)^M.homogeneousDimension ≤
      ((M.sampleWindow t a b m ×ˢ Ico c (c+t)).card : ℝ) := by
    have h := M.sampleChart_card t a b m
    rw [sampleChart,card_map,card_product,Int.card_Ico,add_sub_cancel_left,Int.toNat_natCast] at h
    rw [card_product,Int.card_Ico,add_sub_cancel_left,Int.toNat_natCast,mul_comm _ t,h,Nat.cast_pow,one_mul]
  have hs : 0 ≤ σ := by linarith
  let A := M.productWindowNormConstant (M.sampleBaseRadius P) 1
  let B := M.productWindowNormConstant (M.sampleBaseRadius P) (1/(L:ℝ)^M.homogeneousDimension)
  have bound (X : ℝ) (hx : X ≤ |A|+|B|) : X*τ ≤ M.companionConstant L P*σ :=
    calc X*τ ≤ (|A|+|B|)*(2*σ) := mul_le_mul hx hts hτ (by positivity)
         _ = 2*(|A|+|B|)*σ := by ring
  rw [columnKernel,M.columnScale_probability]
  cases old with
  | false =>
    have h := M.truncateLevels_window_norm .S hL K k G hτ _ _ hr zero_lt_one _ hw hv
    exact h.trans (bound A ((le_abs_self A).trans (le_add_of_nonneg_right (abs_nonneg B))))
  | true =>
    obtain _|j := k
    · exact (ho rfl rfl).elim
    have h := M.truncateLevels_finer_norm .S (N := K) (k := j) hL (by omega) G hτ
      _ _ hr zero_lt_one _ hw hv
    exact h.trans (bound B ((le_abs_self B).trans (le_add_of_nonneg_left (abs_nonneg A))))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

theorem residual_chart_norm :
    ∃ E ≥ (0:ℝ), ∀ (n t : ℕ), 0 < t → 2^n = t →
      ∀ (a b : ℤ) (m : M.Vertical (R := ℤ)) (F : M.TestEntry) {θ : ℝ}, 0 ≤ θ →
      M.CellResidual n F θ →
      tileCountingNorm (entryMatrix (M.sampleRectangle t a b m)
        (M.sampleWindow t a b m) (M.testMatrix t F)) ≤ E*θ := by
  obtain ⟨E,hE,h⟩ := M.sampleChartResidual
  refine ⟨E,hE,fun n t ht he a b m F θ hθ hf => h n t ht he a b m F hθ ?_⟩
  intro p _
  have hc : (2:ℝ)^n = t := by exact_mod_cast he
  rw [← hc]
  exact hf p _ _ Subtype.val_injective Subtype.val_injective

variable {L ℓ K N C : ℕ}

set_option maxHeartbeats 1200000 in
theorem family_charts (hL : 2 ≤ L) (hl : L = 2^ℓ) :
    ∃ E ≥ (0:ℝ), ∀ {K N C : ℕ} {γ : Origins} {q : ℕ → ℤ}, PlaneAllowed γ L K C q →
    ∀ (U : ℕ → Finset M.OriginChartIndex) (G : M.EntryKernel) (H T : ℕ → M.TestEntry)
      {τ σ θ : ℝ}, scale L K 0 ≤ N → M.entrySupported (M.matrixBox N) G →
      (∀ p, ‖G p‖ ≤ 1) → 0 ≤ σ → σ ≤ τ → τ ≤ 2*σ → 0 ≤ θ →
      (∀ k ≤ K, M.CellResidual (markDepth ℓ K k) (H (k+1)-T (k+1)) θ) →
      M.BandCharts (matrixGrid γ) hL H T (M.closedCharts γ q hL K U)
        (M.gridC γ q L K) (M.parentEnd γ q L K false) G τ (M.parentEnd γ q L K true)
        K N (planeCap L C) (M.companionConstant L (planeCap L C)) σ (E*θ) := by
  obtain ⟨E,hE,hb⟩ := M.residual_chart_norm
  refine ⟨E*L,by positivity,?_⟩
  intro K N C γ q hq U G H T τ σ θ hs hg hg' hσ hτ hts hθ hr
  have ht (k : ℕ) : 0 < scale L K k := pow_pos (by omega : 0 < L) _
  have h1 := planeCap_one L C
  have hfin : scale L K (K+1) = 1 := by simp [scale]
  have hl' : (2:ℝ)^ℓ = L := by exact_mod_cast hl.symm
  have hc (k : ℕ) (hk : k ≤ K+1) (b : M.OriginChartIndex) (old : Bool)
      (ho : old = true → k ≠ 0) :=
    M.companion_column hL hk h1 G (hσ.trans hτ) hts _ _ _ b.2 (M.plane_origin hL hq hk b) old ho
  refine ⟨hs,hg,hg',hτ,?_,?_,fun k hk => ⟨M.leftChartPlace γ q hL K U hk⟩,?_,?_,?_,
    fun k hk => ⟨M.columnChartPlace γ q hL K U hk⟩⟩
  · intro k hk b _
    have hw := M.plane_window hL hq (k := k) (by omega) b
    refine ⟨hw.1,hw.2,?_⟩
    refine (hb _ _ (ht k) (markDepth_scale hl K k) _ _ _ _ hθ (hr k hk)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hE (by exact_mod_cast
      (show 1 ≤ L by omega))) hθ
  · intro b _
    have hw := M.plane_window hL hq (k := K+1) le_rfl b
    have h := hr K le_rfl
    rw [show markDepth ℓ K K = ℓ by simp [markDepth]] at h
    have hs := M.residual_single_edge h
    rw [hl'] at hs
    simp only [WindowOffsets,hfin,Nat.cast_one,mul_one] at hw
    refine ⟨hw.1,hw.2,?_⟩
    rw [mul_assoc]
    exact hb 0 1 one_pos (pow_zero _) _ _ _ _ (by positivity) hs
  · intro k hk hk' b _
    exact ⟨M.plane_origin hL hq (by omega) b,M.plane_parent hL hq (by omega) b true,
      fun old => hc k (by omega) b old fun _ => hk'⟩
  · intro b _
    exact hc 0 (by omega) b false (by simp)
  · intro b _
    have ho := M.plane_origin hL hq (k := K+1) le_rfl b
    have hp := M.plane_parent hL hq (k := K+1) le_rfl b true
    have hy := hc (K+1) le_rfl b true (by simp)
    simp only [hfin,Nat.cast_one,mul_one,↓reduceIte] at ho hp
    refine ⟨ho,hp,?_⟩
    let B (t : ℕ) := tileCountingNorm (entryMatrix
      (M.sampleWindow t (γ.1+b.1.1*t) (γ.2.1+b.1.2*t) b.2)
      (Ico (M.gridC γ q L K (K+1) b) (M.gridC γ q L K (K+1) b + t))
      (M.columnKernel hL K G τ (K+1) true))
    have hv : B (scale L K (K+1)) ≤ M.companionConstant L (planeCap L C)*σ := hy
    rw [hfin] at hv
    unfold B at hv
    rw [Nat.cast_one,mul_one,mul_one] at hv
    exact hv

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
namespace NilpotentActions

def matrixDegree (E : ℝ) := 3*E+2

def matrixLoss (C D W Y : ℝ) := 1+(2*C*D+Y*C^3)*W

theorem matrixLoss_nonneg {C D W Y : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D) (hw : 0 ≤ W)
    (hy : 0 ≤ Y) : 0 ≤ matrixLoss C D W Y := by
  unfold matrixLoss
  positivity

theorem matrix_power {C D W Y E J θ α : ℝ}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hw : 0 ≤ W) (hy : 0 ≤ Y) (he : 0 ≤ E)
    (hj : 1 ≤ J) (ht : 0 < θ) (hta : θ ≤ α) (ha : α ≤ 1) :
    let R := C*(J/α)^E
    Real.sqrt ((2*R*(D*J^((3:ℝ)/2))+Y*R*R^2)*W) ≤
      matrixLoss C D W Y * (J/θ)^matrixDegree E := by
  intro R
  have hJ : 0 < J := zero_lt_one.trans_le hj
  have hα := ht.trans_le hta
  let x := J/θ
  have hjx : J ≤ x := (le_div_iff₀ ht).mpr (mul_le_of_le_one_right hJ.le (hta.trans ha))
  have hx : 1 ≤ x := hj.trans hjx
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hr : 0 ≤ R := by unfold R; positivity
  have hr' : R ≤ C*x^E := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hJ.le ht hta) he) hc
  have hj' : J^((3:ℝ)/2) ≤ x^(2:ℝ) :=
    (Real.rpow_le_rpow hJ.le hjx (by norm_num : (0:ℝ) ≤ 3/2)).trans
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  have h₁ : 2*R*(D*J^((3:ℝ)/2)) ≤ 2*C*D*x^matrixDegree E := by
    calc
      _ ≤ 2*(C*x^E)*(D*x^(2:ℝ)) := by gcongr
      _ = 2*C*D*x^(E+2) := by rw [Real.rpow_add hp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
        (by unfold matrixDegree; linarith)) (by positivity)
  have h₂ : Y*R*R^2 ≤ Y*C^3*x^matrixDegree E := by
    calc
      _ ≤ Y*(C*x^E)*(C*x^E)^2 := by gcongr
      _ = Y*C^3*x^(E+E+E) := by rw [Real.rpow_add hp,Real.rpow_add hp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
        (by unfold matrixDegree; linarith)) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) hw
  have h₄ : 1 ≤ x^matrixDegree E :=
    Real.one_le_rpow hx (by unfold matrixDegree; positivity)
  let z := (2*R*(D*J^((3:ℝ)/2))+Y*R*R^2)*W
  have hz : 0 ≤ z := by unfold z; positivity
  have h₅ : Real.sqrt z ≤ 1+z := by nlinarith [sq_nonneg (Real.sqrt z-1),Real.sq_sqrt hz]
  refine h₅.trans ((add_le_add h₄ h₃).trans_eq ?_)
  change _ = matrixLoss C D W Y*x^matrixDegree E
  unfold matrixLoss
  ring

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

def planeLine (L C : ℕ) : ℝ := 2*(planeCap L C:ℝ)+2

theorem planeLine_nonneg (L C : ℕ) : 0 ≤ planeLine L C := by unfold planeLine; positivity

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

theorem family_offsets {L C K : ℕ} (hL : 2 ≤ L) {γ : Origins} {q : ℕ → ℤ}
    (hq : PlaneAllowed γ L K C q) (V : ℕ → Finset M.OriginChartIndex) :
    ∀ i ∈ M.windowIndices K V, M.LineOffset (matrixGrid γ) (M.parentEnd γ q L K false)
      L K (planeLine L C) i := by
  rintro ⟨k,b⟩ hi
  have hk := ((M.mem_windowIndices K V _).mp hi).2.1
  exact M.lineOffset_of_window (matrixGrid γ) (M.gridC γ q L K) (M.parentEnd γ q L K false) hL
    (M.plane_window hL hq (Nat.le_succ_of_le hk) b)

set_option maxHeartbeats 1600000 in
theorem matrix_order {L ℓ C e : ℕ} (hL : 2 ≤ L) (hl : L = 2^ℓ) (he : 0 < e) (hd : 2^e ∣ L)
    {A B E β A₀ C₀ : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hE : 0 ≤ E) (hβ : 0 < β)
    (hc₀ : 0 ≤ C₀) (hr : M.RawTestVariation L (planeLine L C) A₀ β C₀) :
    ∃ ω > (0:ℝ), ∃ U ≥ (0:ℝ),
    ∀ {K N m l₀ n : ℕ} {γ : Origins} {q : ℕ → ℤ} {J τ : ℝ},
      0 < m → 1 ≤ J → PlaneAllowed γ L K C q → scale L K 0 ≤ N →
      ∀ {F : M.EntryKernel} (P : M.BandFactorization .P hL K N F (maskBand n))
        (G : M.EntryKernel) (H T : ℕ → M.TestEntry) (Q : Finset M.MatrixEntry),
      M.entrySupported (M.matrixBox N) G → (∀ p, ‖G p‖ ≤ 1) →
      maskBand n ≤ τ → τ ≤ 2*maskBand n →
      (∀ k x r, ‖H k x r‖ ≤ 1) →
      (∀ x r, (∑ j ∈ range K, M.testDelta H (j+1) x r) ≤ 2*J) →
      (Q.card:ℝ) ≤ A₀*M.bandVolume N →
      M.ActiveRowBound hL P H (planeLine L C) (firstCut J β (maskBand n)) Q →
      (n ≤ l₀ → T = 0) →
      M.ListSummary L ℓ K N H T (A*thresholdSchedule m l₀ n)
        (B*(J/thresholdSchedule m l₀ n)^E) →
      ∀ (V : ℕ → Finset M.OriginChartIndex) (e' : ℕ),
      let θ := thresholdSchedule m l₀ (n+1)
      M.matrixBandCost (matrixGrid γ) hL H T (M.closedCharts γ q hL K V)
        (M.gridC γ q L K) G τ K F (maskBand n) e e' ≤
        U*M.bandVolume N*(if n+1 ≤ l₀ then Real.sqrt J
          else θ+(J/θ)^matrixDegree E*(maskBand n)^ω) := by
  obtain ⟨Z,hz,hz'⟩ := M.family_charts hL hl
  have hP := planeCap_one L C
  have hac := M.companionConstant_nonneg L (planeCap L C)
  obtain ⟨R,hR,hraw⟩ := M.matrixBandRaw_norm hL (mul_nonneg hz ha) he hd hP hac (planeLine L C)
  obtain ⟨p,hp,X,W,Y,hx,hw,hy,hfine⟩ := M.matrixBand hL he hd hl hP hac hβ hc₀ hr
  let U := R+2*X*Z*A+matrixLoss B C₀ W Y
  have hM := matrixLoss_nonneg hb hc₀ hw hy
  refine ⟨_,matrixBand_gain hp hβ,U,by unfold U; positivity,?_⟩
  intro K N m l₀ n γ q J τ hm hj hq hs F P G H T Q hg hg' ht ht' hh hv hQ hactive ht0 hsumm V e' θ
  let α := thresholdSchedule m l₀ n
  have hα : 0 < α := by unfold α thresholdSchedule; positivity
  have hα' : α ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hθ : 0 < θ := by unfold θ thresholdSchedule; positivity
  have hJ : 0 < J := zero_lt_one.trans_le hj
  have hV : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  have hσ := maskBand_pos n
  let I := M.closedCharts γ q hL K V
  let c := M.gridC γ q L K
  let c₀ := M.parentEnd γ q L K false
  let a₀ := M.parentEnd γ q L K true
  have hc := hz' hq V G H T hs hg hg' hσ.le ht ht' (mul_nonneg ha hα.le) hsumm.residual
  have ho := M.family_offsets hL hq I
  split
  next hi =>
    have hi' : n ≤ l₀ := by omega
    have hz0 : α = 1 := thresholdSchedule_initial hm hi'
    rw [ht0 hi',hz0,mul_one] at hc
    rw [ht0 hi']
    refine (hraw (matrixGrid γ) P H I c c₀ G τ a₀ hσ hj hc hh ho hv e').trans ?_
    rw [mul_right_comm R]
    have he' : R ≤ U := (le_add_of_nonneg_right (by positivity : 0 ≤ 2*X*Z*A)).trans
      (le_add_of_nonneg_right hM)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he' hV) (Real.sqrt_nonneg _)
  next hi =>
    have hy' := thresholdSchedule_succ (l₀ := l₀) (l := n) hm
    have hB : 0 ≤ B*(J/α)^E := by positivity
    have hd' := hfine (matrixGrid γ) P H T I c c₀ G τ a₀ hj (mul_nonneg hz (mul_nonneg ha hα.le))
      hB hB hc (hsumm.changes _ _) (hsumm.raw _ _) Q hQ hactive ho hv e'
    refine hd'.trans ?_
    rw [mul_right_comm U]
    apply mul_le_mul_of_nonneg_right _ hV
    rw [mul_add U]
    apply add_le_add
    · calc
        X*(Z*(A*α)) ≤ X*(Z*(A*(2*θ))) := by
          have hαθ : α ≤ 2*θ := hy'.2
          gcongr
        _ = 2*X*Z*A*θ := by ring
        _ ≤ U*θ := mul_le_mul_of_nonneg_right
          ((le_add_of_nonneg_left hR).trans (le_add_of_nonneg_right hM)) hθ.le
    · have ht' : θ ≤ α := hy'.1
      have hp' := matrix_power hb hc₀ hw hy hE hj hθ ht' hα'
      have hmm : matrixLoss B C₀ W Y ≤ U := le_add_of_nonneg_left (by positivity)
      rw [← mul_assoc U]
      exact mul_le_mul_of_nonneg_right (hp'.trans
        (mul_le_mul_of_nonneg_right hmm (by positivity))) (by positivity)

end GradedModel
end NilpotentActions
end

noncomputable section
namespace NilpotentActions

theorem combine_matrix_orders {x y U W V J θ b p q : ℝ} {n l₀ : ℕ}
    (hu : 0 ≤ U) (hw : 0 ≤ W) (hv : 0 ≤ V) (hj : 0 ≤ J) (ht : 0 < θ)
    (h : x ≤ U*V*(if n+1 ≤ l₀ then Real.sqrt J else θ+(J/θ)^b*(maskBand n)^p))
    (g : y ≤ W*V*(if n+1 ≤ l₀ then Real.sqrt J else θ+(J/θ)^b*(maskBand n)^q)) :
    x+y ≤ (U+W)*V*(if n+1 ≤ l₀ then Real.sqrt J else θ+(J/θ)^b*(maskBand n)^(min p q)) := by
  rw [add_mul,add_mul]
  have step (r : ℝ) (hr : min p q ≤ r) :
      (if n+1 ≤ l₀ then Real.sqrt J else θ+(J/θ)^b*(maskBand n)^r) ≤
      (if n+1 ≤ l₀ then Real.sqrt J else θ+(J/θ)^b*(maskBand n)^(min p q)) := by
    split
    · exact le_rfl
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (maskBand_pos n) (maskBand_le_one n) hr)
      (by positivity))
  exact add_le_add (h.trans (mul_le_mul_of_nonneg_left (step p (min_le_left _ _)) (mul_nonneg hu hv)))
    (g.trans (mul_le_mul_of_nonneg_left (step q (min_le_right _ _)) (mul_nonneg hw hv)))

end NilpotentActions
end
