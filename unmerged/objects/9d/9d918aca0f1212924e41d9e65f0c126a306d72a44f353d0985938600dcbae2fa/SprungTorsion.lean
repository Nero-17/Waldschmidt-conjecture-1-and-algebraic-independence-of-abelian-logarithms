import Q484.Signed.KummerRationalPlaces

namespace Q484.Signed
open scoped Classical
noncomputable section

theorem reduction_no_p_torsion {p : ℕ} {a : ℤ} (ha : (p : ℤ) ∣ a)
    {D : Type*} [AddCommGroup D] [Fintype D]
    (hcard : (Fintype.card D : ℤ) = (p : ℤ) + 1 - a)
    (x : D) (hx : p • x = 0) : x = 0 := by
  have hc : (Fintype.card D : ℤ) • x = 0 := by
    simpa using (card_nsmul_eq_zero x)
  obtain ⟨k,rfl⟩ := ha
  rw [hcard, sub_smul, add_smul, mul_comm (p : ℤ) k, mul_smul] at hc
  simpa [hx] using hc

theorem sprung_exact_no_p_torsion {p : ℕ} {a : ℤ} (ha : (p : ℤ) ∣ a)
    {V L D : Type*} [AddCommGroup V] [AddCommGroup L] [AddCommGroup D] [Fintype D]
    (inc : V →+ L) (red : L →+ D) (hinj : Function.Injective inc)
    (hex : Function.Exact inc red)
    (hcard : (Fintype.card D : ℤ) = (p : ℤ) + 1 - a)
    (sprung : ∀ v : V, p • v = 0 → v = 0) (x : L) (hx : p • x = 0) : x = 0 := by
  obtain ⟨v,rfl⟩ := (hex x).mp (reduction_no_p_torsion ha hcard (red x)
    (by rw [← map_nsmul, hx, map_zero]))
  have hv : p • v = 0 := hinj (by rw [map_nsmul, hx, map_zero])
  rw [sprung v hv, map_zero]

variable (p : ℕ) [Fact p.Prime] (Wq : WeierstrassCurve.Affine ℚ)
local notation "vₚ" => (some (Subtype.mk p (Fact.out : p.Prime) : Nat.Primes) : RationalPlace)
local notation "Pts" => kummerLocalPoints Wq (rationalLocalClosure vₚ)

def sprungLayerPoints (i : ℕ) : AddSubgroup Pts :=
  letI := kummerLocalAction Wq (rationalLocalAction vₚ)
  { carrier := {y | ∀ g : rationalLocalGroup vₚ,
        (∀ z : rationalLocalClosure vₚ, z^(p^(i+1)) = 1 → g z = z) → g • y = y}
    zero_mem' := fun g _ => smul_zero g
    add_mem' := fun {x y} hx hy g h => by rw [smul_add, hx g h, hy g h]
    neg_mem' := fun {x} hx g h => by rw [smul_neg, hx g h] }

theorem sprung_actual_no_p_torsion {a : ℤ} (ha : (p : ℤ) ∣ a)
    {V : ℕ → Type*} [∀ i, AddCommGroup (V i)]
    {D : Type*} [AddCommGroup D] [Fintype D]
    (inc : ∀ i, V i →+ ↥(sprungLayerPoints p Wq i))
    (red : ∀ i, ↥(sprungLayerPoints p Wq i) →+ D)
    (hinj : ∀ i, Function.Injective (inc i))
    (hex : ∀ i, Function.Exact (inc i) (red i))
    (hcard : (Fintype.card D : ℤ) = (p : ℤ) + 1 - a)
    (sprung : ∀ i (v : V i), p • v = 0 → v = 0) :
    letI := kummerLocalAction Wq (rationalLocalAction vₚ)
    ∀ (i : ℕ) (y : Pts),
      (∀ g : rationalLocalGroup vₚ, (∀ z : rationalLocalClosure vₚ,
        z^(p^(i+1)) = 1 → g z = z) → g • y = y) → p • y = 0 → y = 0 := by
  intro _ i y hy hp
  have h := sprung_exact_no_p_torsion ha (inc i) (red i) (hinj i) (hex i) hcard
    (sprung i) ⟨y,hy⟩ (by exact Subtype.ext hp)
  exact congrArg Subtype.val h

end
end Q484.Signed
