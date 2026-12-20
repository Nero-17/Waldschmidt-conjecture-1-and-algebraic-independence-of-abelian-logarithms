import Q484.Crystal.ExceptionNeroFirstVeluKernelSumActual
import Q484.Crystal.ExceptionNeroFirstVeluArchPer
import Q484.Crystal.ExceptionNeroFirstVeluManyBase
import Q484.Crystal.ExceptionNeroFirstManyAtThreeFunctor
import Q484.MixedSlots.FirstPeriodVeluDF

namespace Q484.Crystal.NeroFirstCopy
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.JointCrystal Q484.MixedSlots
open WeierstrassCurve WeierstrassCurve.Affine Q484.CrystalFull Q484.Spectral Q484.OneEquation
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 7000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true

theorem firstVeluManyPer {F I : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [Countable I] {L₀ : Type} [Field L₀] [CharZero L₀] [IsAlgClosed L₀]
    [Algebra F L₀] [DecidableEq L₀] [Algebra L₀ ℂ] [IsScalarTower F L₀ ℂ]
    {base : I ⊕ (I × Fin 4) → AbelianVariety F}
    {extn : ∀ r, VectorExtension (base r)}
    {emb : ∀ r, (base r).variety.left ⟶ space (Fin 3) F} [∀ r, IsClosedImmersion (emb r)]
    {s : ∀ r i, standardObject (base r) (emb r) i ⟶ (extn r).total}
    {c g₂ : I ⊕ (I × Fin 4) → F} (g₃ : I ⊕ (I × Fin 4) → F)
    (data : ∀ r, MarkedArchClassical (extn r) (emb r) (s r) (c r) (g₂ r))
    (proj : ∀ r, ℂ →+ (markedShort (algebraMap F ℂ (g₂ r)) (algebraMap F ℂ (g₃ r))).Point)
    (ker : ∀ r z, proj r z = 0 ↔ ∃ v, (data r).Λ v = z)
    (onto : ∀ r, Function.Surjective (proj r))
    (vc : ∀ l : I × Fin 4, Point (((markedShort (g₂ (.inl l.1)) (g₃ (.inl l.1))).baseChange L₀).baseChange ℂ) →+
      Point (((markedShort (g₂ (.inr l)) (g₃ (.inr l))).baseChange L₀).baseChange ℂ))
    (dualC : ∀ l : I × Fin 4, Point (((markedShort (g₂ (.inr l)) (g₃ (.inr l))).baseChange L₀).baseChange ℂ) →+
      Point (((markedShort (g₂ (.inl l.1)) (g₃ (.inl l.1))).baseChange L₀).baseChange ℂ))
    (degree : ∀ l z, dualC l (vc l z) = firstDenominator l.2 ^ 2 • z)
    {D Z : I × Fin 4 → Type} [∀ l, AddCommGroup (D l)] [∀ l, AddCommGroup (Z l)]
    (φ : ∀ l, D l →+ Z l) [∀ l, Fintype (φ l).ker] [∀ l, DecidableEq (φ l).ker]
    (iota : ∀ l : I × Fin 4, D l → Point (((markedShort (g₂ (.inl l.1)) (g₃ (.inl l.1))).baseChange L₀).baseChange ℂ))
    (native : ∀ l, Finite (vc l).ker ∧ Nat.card (vc l).ker = Nat.card (φ l).ker ∧
      ∃ i : (φ l).ker ≃+ (vc l).ker, ∀ x, (i x).val = iota l x.val)
    (X : ∀ l, (φ l).ker → L₀)
    (coord : ∀ l (x : (φ l).ker), x ≠ 0 → ∀ z,
      markedTransport (markedComplexCurve (F:=L₀) (g₂ (.inl l.1)) (g₃ (.inl l.1)))
        (iota l x.val) = proj (.inl l.1) z → algebraMap L₀ ℂ (X l x) = (data (.inl l.1)).X z)
    (a S : I × Fin 4 → F)
    (sum : ∀ l, (∑ x ∈ Finset.univ.erase (0 : (φ l).ker), X l x) = algebraMap F L₀ (S l))
    (uniform : ∀ l z, vc l ((markedTransport (markedComplexCurve (F:=L₀)
        (g₂ (.inl l.1)) (g₃ (.inl l.1)))).symm (proj (.inl l.1) z)) =
      (markedTransport (markedComplexCurve (F:=L₀) (g₂ (.inr l)) (g₃ (.inr l)))).symm
        (proj (.inr l) (algebraMap F ℂ (a l)*z)))
    {aux : I ⊕ (I × Fin 4) → Prop}
    (arch : ∀ r, 0 < ((data r).periods.a / (data r).periods.b).im ∧
      (data r).X = FW.wp (data r).periods ∧
      (∀ z, (data r).S z ≠ 0 → HasDerivAt (data r).ζ (-(data r).X z) z) ∧ aux r) :
    let A := fun l : I × Fin 4 => firstVeluMatrixLift l.2 (a l) (S l) (Nat.card (φ l).ker : F)
    ∀ l z, (data (.inl l.1)).expV z = 0 →
      (data (.inr l)).expV (firstPeriodVeluDF (A l) (firstQuotientScale l.2) z) = 0 := by
  intro A
  have row (l : I × Fin 4) : (firstQuotientScale l.2 : F) * A l 0 0 = a l :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0)
      (firstVeluMatrixLift_scale l.2 (a l) (S l) (Nat.card (φ l).ker : F))
  obtain ⟨b,hb,ha,⟨q,hq⟩,e,he⟩ := firstVeluManyBaseActual (L₀ := L₀) g₃ data proj ker onto vc dualC degree A
    (fun l z => by rw [row]; exact uniform l z)
  simp only [row] at hb ha
  intro l
  letI : Finite (vc l).ker := (native l).1
  letI : Finite (b l).ker := Finite.of_injective (e l) (e l).injective
  letI : Fintype (b l).ker := Fintype.ofFinite _
  have card := (Nat.card_congr (e l).toEquiv).trans (native l).2.1
  dsimp only [A]
  rw [← card]
  refine firstVeluArchPer _ _ l.2 (b l) q (hq l) (a l) (S l)
    (fun h => ha l (by rw [h,map_zero])) (hb l) (arch _).2.2.1 (arch _).2.2.1
    (arch _).1 (arch _).2.1 (arch _).1 (arch _).2.1 ?_
  intro h _ hh
  have t := firstVeluKernelSumActual (φ l) (b l) (vc l) (iota l)
    (markedTransport (markedComplexCurve (F:=L₀) (g₂ (.inl l.1)) (g₃ (.inl l.1))))
    (data (.inl l.1)).projC (proj (.inl l.1)) (native l) (e l) (he l) h hh (X l)
    (data (.inl l.1)).X (coord l)
  rw [sum, ← IsScalarTower.algebraMap_apply F L₀ ℂ] at t
  exact t.symm

#print axioms firstVeluManyPer
end Q484.Crystal.NeroFirstCopy
