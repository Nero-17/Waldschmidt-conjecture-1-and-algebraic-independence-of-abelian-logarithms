import Q484.CrystalFull.Descend72NormPole23

namespace Q484.CrystalFull
open IsDiscreteValuationRing

/-- On the distinguished branch X,Y,Z have orders 1,0,3. Other
branches contribute units to the same three section norms. -/
theorem descend72NormOrder23 {R S I : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Algebra R S] [Module.Finite R S] [Module.Free R S]
    [Fintype I] {π : R} (hπ : Irreducible π) {t : S} (ht : Irreducible t)
    (pos : 0 < Module.finrank R S) (u : Sˣ)
    (ram : algebraMap R S π = ↑u * t ^ Module.finrank R S)
    (X Y Z : S) (hx : X ≠ 0) (hy : IsUnit Y) (hz : Z ≠ 0)
    (lx : Module.length S (S ⧸ Ideal.span {X}) = 1)
    (lz : Module.length S (S ⧸ Ideal.span {Z}) = 3)
    (a b c : I → Rˣ) :
    let A := Algebra.norm R X * ∏ i, (a i : R)
    let B := Algebra.norm R Y * ∏ i, (b i : R)
    let C := Algebra.norm R Z * ∏ i, (c i : R)
    addVal R A = 1 ∧ addVal R B = 0 ∧ addVal R C = 3 ∧
      addVal R C = addVal R A + 2 ∧ addVal R C = addVal R B + 3 := by
  intro A B C
  have aux (x : S) (d : I → Rˣ) :
      addVal R (Algebra.norm R x * ∏ i, (d i : R)) = addVal R (Algebra.norm R x) := by
    have hd : IsUnit (∏ i, (d i : R)) := by
      exact ⟨∏ i, d i, by simp⟩
    rw [addVal_mul, addVal_eq_zero_iff.mpr hd, add_zero]
  have ha : addVal R A = 1 := (aux X a).trans
    ((descend72NormPole23 hπ ht pos u ram X hx).trans lx)
  have hb : addVal R B = 0 := (aux Y b).trans
    (addVal_eq_zero_iff.mpr (hy.map (Algebra.norm R)))
  have hc : addVal R C = 3 := (aux Z c).trans
    ((descend72NormPole23 hπ ht pos u ram Z hz).trans lz)
  refine ⟨ha, hb, hc, ?_, ?_⟩
  · rw [ha, hc]
    norm_num
  · rw [hb, hc, zero_add]

#print axioms descend72NormOrder23

/-- Regular reciprocal coordinates on the distinguished branch have
lengths two and three. The same denominator section is used twice. -/
theorem descend72NormReciprocal23 {R S I : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Algebra R S] [Module.Finite R S] [Module.Free R S]
    [Fintype I] {π : R} (hπ : Irreducible π) {t : S} (ht : Irreducible t)
    (pos : 0 < Module.finrank R S) (u : Sˣ)
    (ram : algebraMap R S π = ↑u * t ^ Module.finrank R S)
    (X Y Z r s : S) (hr : r ≠ 0) (hs : s ≠ 0)
    (xr : Z = X * r) (ys : Z = Y * s)
    (lr : Module.length S (S ⧸ Ideal.span {r}) = 2)
    (ls : Module.length S (S ⧸ Ideal.span {s}) = 3)
    (a b c : I → Rˣ) :
    let A := Algebra.norm R X * ∏ i, (a i : R)
    let B := Algebra.norm R Y * ∏ i, (b i : R)
    let C := Algebra.norm R Z * ∏ i, (c i : R)
    addVal R C = addVal R A + 2 ∧ addVal R C = addVal R B + 3 := by
  intro A B C
  have aux (x : S) (d : I → Rˣ) :
      addVal R (Algebra.norm R x * ∏ i, (d i : R)) = addVal R (Algebra.norm R x) := by
    have hd : IsUnit (∏ i, (d i : R)) := ⟨∏ i, d i, by simp⟩
    rw [addVal_mul, addVal_eq_zero_iff.mpr hd, add_zero]
  dsimp only [A, B, C]
  rw [aux Z c, aux X a, aux Y b]
  constructor
  · rw [xr, map_mul, addVal_mul, descend72NormPole23 hπ ht pos u ram r hr, lr]
  · rw [ys, map_mul, addVal_mul, descend72NormPole23 hπ ht pos u ram s hs, ls]

#print axioms descend72NormReciprocal23
end Q484.CrystalFull
