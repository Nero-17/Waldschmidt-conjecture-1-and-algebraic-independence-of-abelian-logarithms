import Q484.MixedFull.MixedGridArchRows
import Q484.MixedFull.GridProjection
import Q484.Readout.RowHeightEquiv

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.ReceivingFull Q484.Division Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {n dim N : ℕ} {T : Type}
local notation "Y" => FullGrid (Fin n ⊕ T) N

def mixedHeightProj (a : Option T) (y : Y) : FullGrid (Fin n) N :=
  (y.1, fun i => match a with
    | none => y.2.1 (.inl i)
    | some t => y.2.2 (.inr t) (.inl i),
    fun j i => y.2.2 (.inl j) (.inl i))

theorem mixedHeightProj_add [NeZero N] (a : Option T) (x y : Y) :
    mixedHeightProj a (x+y) = mixedHeightProj a x + mixedHeightProj a y := by
  cases a <;> rfl

variable [NeZero N] {K F : Type} [Field K] [Field F] [Algebra K F]
    {V : AbelianVariety K} {E : VectorExtension V} {base : fieldSource K ⟶ E.total}
    {ρ : Type} [Fintype ρ] (e : Fin dim ≃ Fin n ⊕ T)
    (C : RegularChart E.total base ρ)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hl : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))

include hl in
theorem mixedRowHeight_bound (y : Y) (ψ : F →+* ℂ) {B : ℝ}
    (hb : ∀ a : Option T, rowHeight C 0 pureLabel (mixedHeightProj a y) ψ ≤ B) :
    let Z := fun i : Option (Fin dim) => (gridBlock 0 label y (i.map e)).1
    ∀ (hy : mixedKeep C Z) i t,
      ‖ψ (sectionValue C.U (C.coord t) (Z i).toMul.left (hy i))‖ ≤ B := by
  intro Z hy i t
  let f : Option T → Option (Fin n) → Option (Fin dim) := fun a j =>
    (match j with
     | none => a.map Sum.inr
     | some k => some (Sum.inl k)).map e.symm
  have eq (a : Option T) (j : Option (Fin n)) :
      gridBlock 0 pureLabel (mixedHeightProj a y) j = Z (f a j) := by
    cases j with
    | none => cases a <;> simp [f,Z,gridBlock,mixedHeightProj,hl]
    | some k => simp [f,Z,gridBlock,mixedHeightProj,hl]
  have keep (a : Option T) : chartKeep C 0 pureLabel (mixedHeightProj a y) := by
    intro j
    rw [eq]
    exact hy _
  have covers : ∃ a j, f a j = i := by
    cases i with
    | none => exact ⟨none,none,rfl⟩
    | some u =>
      rcases hu : e u with k | v
      · exact ⟨none,some k,congrArg some ((congrArg e.symm hu.symm).trans (e.symm_apply_apply u))⟩
      · exact ⟨some v,none,congrArg some ((congrArg e.symm hu.symm).trans (e.symm_apply_apply u))⟩
  obtain ⟨a,j,hij⟩ := covers
  have h := (rowHeight_bound C 0 pureLabel (mixedHeightProj a y) ψ (keep a) j t).trans (hb a)
  have he := (eq a j).trans (congrArg Z hij)
  let bound := fun w : E.ambientPoints F =>
    ∀ hw : w.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
      ‖ψ (sectionValue C.U (C.coord t) w.toMul.left hw)‖ ≤ B
  have hh : bound (gridBlock 0 pureLabel (mixedHeightProj a y) j) := fun _ => h
  rw [he] at hh
  exact hh (hy i)

variable [Fintype T] [DecidableEq T]

def mixedHeightBad (bad : Finset (FullGrid (Fin n) N)) : Finset Y :=
  univ.filter fun y => ∃ a : Option T, mixedHeightProj a y ∈ bad

theorem mixedHeightBad_sample (bad : Finset (FullGrid (Fin n) N)) (sample : Finset Y)
    {c : ℕ} (hs : ∀ (a : Option T) (z : FullGrid (Fin n) N),
      (sample.filter fun y => z + mixedHeightProj a y ∈ bad).card ≤ c) (x : Y) :
    (sample.filter fun y => x+y ∈ mixedHeightBad bad).card ≤ (Fintype.card T+1)*c := by
  let pieces := fun a : Option T =>
    sample.filter fun y => mixedHeightProj a x + mixedHeightProj a y ∈ bad
  refine le_trans (b := (univ.biUnion pieces).card) (card_le_card ?_) ?_
  · intro y hy
    obtain ⟨h,hbad⟩ := mem_filter.mp hy
    obtain ⟨a,ha⟩ := (mem_filter.mp hbad).2
    rw [mixedHeightProj_add] at ha
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨h,ha⟩⟩
  · refine card_biUnion_le.trans ((sum_le_sum (fun a _ => hs a (mixedHeightProj a x))).trans ?_)
    simp [Fintype.card_option]

end
end Q484.Mixed
