import Q484.CrystalFull.Descend72NormNormalize23
import Q484.CrystalFull.Descend72NormLeading23

namespace Q484.CrystalFull
open IsLocalRing IsDiscreteValuationRing

theorem descend72NormUnitLeading23 {R K P D F : Type*}
    [CommRing R] [IsLocalRing R] [Field K] [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] [Field F]
    (i : R →+* K) (inj : Function.Injective i) (X Y : P → R)
    (ind : LinearIndependent (ResidueField R)
      (descend72NormFunctionsN7 (residue R ∘ X) (residue R ∘ Y)))
    (c : Fin 6 → K)
    (eq : ∀ p, i (Y p) ^ 2 =
      ∑ m, c m * descend72NormRowN7 (i (X p)) (i (Y p)) m)
    (s : R →+* D) [IsLocalHom s]
    (j : D →+* F) (hj : Function.Injective j) (u : K →+* F)
    (compat : ∀ r, j (s r) = u (i r))
    {t : D} (ht : Irreducible t) (A B C : D)
    (ha : addVal D A = 1) (hb : addVal D B = 0) (hc : addVal D C = 3)
    (generic : (j B / j C) ^ 2 =
      ∑ m, u (c m) * descend72NormRowN7 (j A / j C) (j B / j C) m) :
    ∃ a : Fin 6 → R, i ∘ a = c ∧ IsUnit (a 5) ∧
      ∀ x y : R, i y ^ 2 = ∑ m, c m * descend72NormRowN7 (i x) (i y) m →
        (descend72NormCurveN7 a).toAffine.Equation (a 5 * x) (a 5 * y) ∧
        (descend72NormCurveN7 (residue R ∘ a)).toAffine.Equation
          (residue R (a 5) * residue R x) (residue R (a 5) * residue R y) := by
  obtain ⟨U, V, hx, hy⟩ := descend72NormNormalize23 j hj ht A B C ha hb hc
  rw [hx, hy] at generic
  have hz : residue D t = 0 := by
    by_contra hn
    exact ht.not_isUnit ((residue_ne_zero_iff_isUnit _).mp hn)
  have jt : j t ≠ 0 := fun h => ht.ne_zero (hj (h.trans (map_zero j).symm))
  exact descend72NormLeading23 i inj X Y ind c eq s (residue D) j hj u compat
    t (U : D) (V : D) hz (V.isUnit.map (residue D)).ne_zero jt generic

#print axioms descend72NormUnitLeading23
end Q484.CrystalFull
