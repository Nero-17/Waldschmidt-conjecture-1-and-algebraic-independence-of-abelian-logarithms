import Q484.Katz.Entry77FullSectionsBall
import Q484.Katz.Entry77FullSectionsEnds

namespace Q484.Katz
open Q484.Height Q484.CrystalFull Q484.JointCrystal
open scoped Classical

theorem entry77GridNonzero {T : Type} [AddCommGroup T] {N : ℕ} (h : 2 ≤ N)
    (card : Nat.card (killedBy N T) = N^2) : ∃ t : T, N • t = 0 ∧ t ≠ 0 := by
  by_contra! hz
  have zero (x : killedBy N T) : x = 0 := Subtype.ext (hz x.val x.property)
  letI : Subsingleton (killedBy N T) := ⟨fun x y => (zero x).trans (zero y).symm⟩
  have one : Nat.card (killedBy N T) = 1 := Nat.card_eq_one_iff_unique.mpr
    ⟨inferInstance,inferInstance⟩
  have := Nat.pow_le_pow_left h 2
  omega

theorem entry77GridCardTransfer {T S : Type} [AddCommGroup T] [AddCommGroup S] {N : ℕ}
    (v₀ : killedBy N T ≃+ killedBy N S) (card : Nat.card (killedBy N T) = N^2) :
    Nat.card (killedBy N S) = N^2 :=
  (Nat.card_congr v₀.symm.toEquiv).trans card

theorem entry77GridCenterCount {F K : Type} [Field F] [NumberField F] [NormedField K]
    [CharZero K] [IsAlgClosed K] [IsUltrametricDist K] [CompleteSpace K]
    (φ : F →+* K) (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
    (E₀ E₁ : WeierstrassCurve F) [E₀.IsElliptic] (u : F) (hu : u ≠ 0)
    (N : ℕ) (hN : N ≠ 0) :
    let W₀ := jetModelFive (jetModelCoeffs E₀) (jetModelSlope E₀ E₁ u)
    let U := W₀.map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))
    Nat.card (killedBy N U.toAffine.Point) = N^2 ∧
    ∀ {k : Type} [Field k] [DecidableEq k] (Z : WeierstrassCurve k),
      (killedBy N U.toAffine.Point ≃+ killedBy N Z.toAffine.Point) →
      Nat.card (killedBy N Z.toAffine.Point) = N^2 := by
  intro W₀ U
  have eq : U = E₀.map φ := (entry77FullSectionsEnds φ E₀ E₁ u hu).1
  have hc : Nat.card (killedBy N U.toAffine.Point) = N^2 := by
    rw [eq]
    exact entry77FullSectionsCount φ lattice uniform E₀ N hN
  exact ⟨hc, fun _ _ _ _ v₀ => entry77GridCardTransfer v₀ hc⟩

#print axioms entry77GridNonzero
#print axioms entry77GridCenterCount
end Q484.Katz
