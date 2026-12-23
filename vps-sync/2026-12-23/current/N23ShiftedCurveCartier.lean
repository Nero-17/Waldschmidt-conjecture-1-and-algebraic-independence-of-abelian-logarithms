import JMapTowerN23shift
import N23CharTwoTorsion
import N23PrimaryPointCardinality
import N23CartierUniversalCharacter

namespace Q484.CrystalFull
open Module
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

universe u v
variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2] [DecidableEq k]
    (Y : WeierstrassCurve k) [Y.IsElliptic]

/-- The coordinates identify geometric points, without prescribing their number.
The quotient character is evaluated over every algebra of the same universe. -/
def N23ShiftedCartierFiber (S : AddSubgroup Y.toAffine.Point) (a : ℕ) : Prop :=
  let H := n23PowerKernel S.toSubgroup (2^a)
  ∀ (B : Type u) [CommRing B] [HopfAlgebra k B] [FiniteDimensional k B]
    (_coords : (B →ₐ[k] k) ≃ {x : Y.toAffine.Point // (2^a : ℕ) • x = 0})
    (_dim : finrank k B = (2^a)^2) (I : Ideal B)
    (pair : ∀ (T : Type u) [CommRing T] [Algebra k T],
      ((B ⧸ I) →ₐ[k] T) ≃ (↥H →* Tˣ))
    (_natural : ∀ (T U : Type u) [CommRing T] [CommRing U] [Algebra k T] [Algebra k U]
      (φ : (B ⧸ I) →ₐ[k] T) (f : T →ₐ[k] U) (h : H),
      (pair U (f.comp φ) h : U) = f (pair T φ h : T))
    (_kill : I ≤ RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom),
    let P := Bialgebra.counitAlgHom k B
    Nat.card (B →ₐ[k] k) = 2^a ∧
    ∃ e : (B ⧸ I) ≃ₐ[k] MonoidAlgebra k ↥H,
      (∀ (T : Type u) [CommRing T] [Algebra k T] (φ : (B ⧸ I) →ₐ[k] T) (h : H),
        φ (e.symm (MonoidAlgebra.of k ↥H h)) = (pair T φ h : T)) ∧
      ∃ b : B, b * b = b ∧
        (∀ Q : B →ₐ[k] k, Q b = if Q = P then 1 else 0) ∧
        I = Ideal.span ({1 - b} : Set B) ∧
        finrank k (B ⧸ (I.restrictScalars k)) = 2^a ∧
        (∀ Q : B →ₐ[k] k, I ≤ RingHom.ker Q.toRingHom → Q = P) ∧
        n23CartierPoint I e = P

private theorem n23ShiftedPrimary (S : AddSubgroup Y.toAffine.Point) [Finite S]
    (a d' : ℕ) (odd : Odd d') (size : Nat.card S = 2^a * d') :
    (∀ x : Y.toAffine.Point, (2^a : ℕ) • x = 0 → x ∈ S) ∧
    Nat.card {x : Y.toAffine.Point // (2^a : ℕ) • x = 0} = 2^a ∧
    N23ShiftedCartierFiber Y S a := by
  obtain ⟨_,count,inside⟩ := n23PrimaryPointCardinality S a d' odd size
    (n23_char_two_torsion_unique Y)
  refine ⟨inside,count,?_⟩
  unfold N23ShiftedCartierFiber
  intro H B instB hopf fin coords dim I pair natural kill P
  have points : Nat.card (B →ₐ[k] k) = 2^a := (Nat.card_congr coords).trans count
  letI : Finite S.toSubgroup := inferInstanceAs (Finite S)
  exact ⟨points,n23CartierUniversalCharacter S.toSubgroup a d' odd size points dim I
    pair natural kill⟩

/-- The integer shift and all the subsequent kernel data belong to one β.
Only the separable degree formula for the dual is used to measure its kernel. -/
theorem n23ShiftedCurveCartier {R : Type v} [Ring R] [CharZero R]
    (dual : R →+ R) (fixInt : ∀ m : ℤ, dual (m : R) = (m : R))
    (deg : R → ℤ) (norm : ∀ f : R, f * dual f = (deg f : R))
    (pos : ∀ f, f ≠ 0 → 0 < deg f)
    (α : R) (ns : ∀ z : ℤ, α ≠ (z : R)) (t : ℤ)
    (traceEq : α + dual α = (t : R)) (D : R →+* k)
    (S : R → AddSubgroup Y.toAffine.Point) (finiteKernel : ∀ f, Finite (S f))
    (separableDegree : ∀ f, D (dual f) ≠ 0 → Nat.card (S f) = (deg f).toNat) :
    ∃ m : ℤ, ∃ β : R, β = α + (m : R) ∧ β - (m : R) = α ∧
      0 < deg β ∧ deg β = m^2 + t*m + deg α ∧ D (dual β) ≠ 0 ∧
      Nat.card (S β) = (deg β).toNat ∧
      (Odd (deg β).toNat ∨
        ((∀ z : ℤ, (deg (α + (z : R)) : k) = 0) ∧
          (deg α : k) = 0 ∧ (t : k) = 1 ∧ (m = 0 ∨ m = 1) ∧
          D β = 0 ∧ D (dual β) = 1 ∧
          ∃ a d' : ℕ, 0 < a ∧ Odd d' ∧ (deg β).toNat = 2^a*d' ∧
            (∀ x : Y.toAffine.Point, (2^a : ℕ) • x = 0 → x ∈ S β) ∧
            Nat.card {x : Y.toAffine.Point // (2^a : ℕ) • x = 0} = 2^a ∧
            N23ShiftedCartierFiber Y (S β) a)) := by
  obtain ⟨m,β,shift,undo,positive,formula,sep,casesβ⟩ :=
    n23shift 2 dual fixInt deg norm pos α ns t traceEq D
  have card := separableDegree β sep
  refine ⟨m,β,shift,undo,positive,formula,sep,card,?_⟩
  rcases casesβ with odd | ⟨_,allEven,evenα,trace,small,zero,one,a,d',ha,hd,eq⟩
  · exact Or.inl (Nat.not_even_iff_odd.mp (fun h => odd (even_iff_two_dvd.mp h)))
  · letI : Finite (S β) := finiteKernel β
    exact Or.inr ⟨allEven,evenα,trace,small,zero,one,a,d',ha,hd,eq,
      n23ShiftedPrimary Y (S β) a d' hd (card.trans eq)⟩

#print axioms n23ShiftedCurveCartier
end
end Q484.CrystalFull
