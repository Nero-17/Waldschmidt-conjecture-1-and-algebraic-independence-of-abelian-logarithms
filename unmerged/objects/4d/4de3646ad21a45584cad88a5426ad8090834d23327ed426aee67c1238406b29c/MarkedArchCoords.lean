import Q484.MixedFull.MarkedSynchronousSample
import Q484.MixedFull.TrueVectorArch
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.ReceivingFull Q484.Division Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {n dim N : ℕ} {T : Type}
local notation "Y" => FullGrid (Fin n ⊕ T) N

variable [NeZero N] {K F : Type} [Field K] [Field F] [Algebra K F]
    {V : AbelianVariety K} {E : VectorExtension V} {base : fieldSource K ⟶ E.total}
    {ρ : Type} [Fintype ρ] (e : Fin dim ≃ Fin n ⊕ T)
    (C : RegularChart E.total base ρ)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hl : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))

variable (Q : vectorPoints E T F)
include hl in
theorem markedRowHeight_bound (y : Y) (ψ : F →+* ℂ) {B : ℝ}
    (hb : ∀ a : Option T, rowHeight C (if a.isSome then 0 else Q.1) pureLabel (mixedHeightProj a y) ψ ≤ B) :
    let Z := fun i : Option (Fin dim) => (gridBlock Q label y (i.map e)).1
    ∀ (hy : mixedKeep C Z) i t,
      ‖ψ (sectionValue C.U (C.coord t) (Z i).toMul.left (hy i))‖ ≤ B := by
  intro Z hy i t
  let f : Option T → Option (Fin n) → Option (Fin dim) := fun a j =>
    (match j with
     | none => a.map Sum.inr
     | some k => some (Sum.inl k)).map e.symm
  have eq (a : Option T) (j : Option (Fin n)) :
      gridBlock (if a.isSome then 0 else Q.1) pureLabel (mixedHeightProj a y) j = Z (f a j) := by
    cases j with
    | none => cases a <;> simp [f,Z,gridBlock,mixedHeightProj,hl]
    | some k => simp [f,Z,gridBlock,mixedHeightProj,hl]
  have keep (a : Option T) : chartKeep C (if a.isSome then 0 else Q.1) pureLabel (mixedHeightProj a y) := by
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
  have h := (rowHeight_bound C (if a.isSome then 0 else Q.1) pureLabel (mixedHeightProj a y) ψ (keep a) j t).trans (hb a)
  have he := (eq a j).trans (congrArg Z hij)
  let bound := fun w : E.ambientPoints F =>
    ∀ hw : w.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
      ‖ψ (sectionValue C.U (C.coord t) w.toMul.left hw)‖ ≤ B
  have hh : bound (gridBlock (if a.isSome then 0 else Q.1) pureLabel (mixedHeightProj a y) j) := fun _ => h
  rw [he] at hh
  exact hh (hy i)


variable [Fintype T] [DecidableEq T] [NumberField F]
include hl in
theorem markedArchCoords (arch : Bool × InfinitePlace F → FullGrid (Fin n) N → Prop)
    (B : InfinitePlace F → ℝ)
    (ha : ∀ (v : InfinitePlace F) (b : Bool) z, arch (b,v) z →
      rowHeight C (if b then 0 else Q.1) pureLabel z v.embedding ≤ Real.exp (B v)) :
    ∀ (v : InfinitePlace F) (y : Y), y ∉ markedBad (fun b => arch (b,v)) →
      let Z := fun i : Option (Fin dim) => (gridBlock Q label y (i.map e)).1
      ∀ (hy : mixedKeep C Z) i t,
        ‖v.embedding (sectionValue C.U (C.coord t) (Z i).toMul.left (hy i))‖ ≤ Real.exp (B v) := by
  intro v y hy
  refine markedRowHeight_bound e C label pureLabel hl Q y v.embedding (fun a => ha v _ _ ?_)
  by_contra h
  exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,h⟩)

end
end Q484.Mixed
