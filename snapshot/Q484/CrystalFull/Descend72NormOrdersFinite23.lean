import Q484.CrystalFull.Descend72NormOrders23

namespace Q484.CrystalFull
open IsLocalRing IsDiscreteValuationRing

/-- The origin lies in the Y chart. Thus the common denominator has
finite order and the two differences are ordinary natural numbers. -/
theorem descend72NormOrdersFinite23 {R S I : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Algebra R S] [Module.Finite R S] [Module.Free R S]
    [IsLocalHom (algebraMap R S)] [Fintype I]
    (e : ResidueField R ≃ₗ[ResidueField R] ResidueField S)
    {π : R} (hπ : Irreducible π) {t : S} (ht : Irreducible t)
    (X Y Z r s : S) (hy : IsUnit Y) (hr : r ≠ 0) (hs : s ≠ 0)
    (xr : Z = X * r) (ys : Z = Y * s)
    (lr : Module.length S (S ⧸ Ideal.span {r}) = 2)
    (ls : Module.length S (S ⧸ Ideal.span {s}) = 3)
    (a b c : I → Rˣ) :
    let A := Algebra.norm R X * ∏ i, (a i : R)
    let B := Algebra.norm R Y * ∏ i, (b i : R)
    let C := Algebra.norm R Z * ∏ i, (c i : R)
    C ≠ 0 ∧ addVal R A = 1 ∧ addVal R B = 0 ∧ addVal R C = 3 ∧
      (addVal R C).toNat - (addVal R A).toNat = 2 ∧
      (addVal R C).toNat - (addVal R B).toNat = 3 := by
  intro A B C
  obtain ⟨h₁, h₂⟩ := descend72NormOrders23 e hπ ht X Y Z r s hr hs xr ys lr ls a b c
  change addVal R C = addVal R A + 2 at h₁
  change addVal R C = addVal R B + 3 at h₂
  have hb : addVal R B = 0 := by
    have hu : IsUnit (∏ i, (b i : R)) := ⟨∏ i, b i, by simp⟩
    exact addVal_eq_zero_iff.mpr ((hy.map (Algebra.norm R)).mul hu)
  have hc : addVal R C = 3 := by rw [h₂, hb, zero_add]
  have hn : C ≠ 0 := by
    intro hz
    rw [hz, addVal_zero] at hc
    exact (by decide : (⊤ : ℕ∞) ≠ 3) hc
  have ha : addVal R A = 1 := by
    rw [hc] at h₁
    generalize addVal R A = n at h₁ ⊢
    enat_to_nat
    omega
  refine ⟨hn, ha, hb, hc, ?_, ?_⟩
  · rw [hc, ha]
    decide
  · rw [hc, hb]
    decide

#print axioms descend72NormOrdersFinite23
end Q484.CrystalFull
