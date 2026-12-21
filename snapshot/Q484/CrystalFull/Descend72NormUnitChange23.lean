import Q484.CrystalFull.Descend72NormUnitLeading23
import Q484.CrystalFull.Descend72NormChange23

namespace Q484.CrystalFull
open IsLocalRing IsDiscreteValuationRing WeierstrassCurve

theorem descend72NormUnitChange23 {R K P D F k : Type*}
    [CommRing R] [IsLocalRing R] [Field K] [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] [Field F] [Field k]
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
      ∑ m, u (c m) * descend72NormRowN7 (j A / j C) (j B / j C) m)
    (φ : ResidueField R →+* k) (W : WeierstrassCurve k) [W.IsElliptic]
    (r v w : k)
    (change : ∀ (a : Fin 6 → R), i ∘ a = c → ∀ z : kˣ,
      (z : k) = φ (residue R (a 5)) →
      (descend72NormCurveN7 (residue R ∘ a)).map φ =
        (⟨z, r, v, w⟩ : VariableChange k) • W) :
    ∃ (a : Fin 6 → R) (T : VariableChange k), i ∘ a = c ∧ IsUnit (a 5) ∧
      (T.u : k) = φ (residue R (a 5)) ∧ T.r = r ∧ T.s = v ∧ T.t = w ∧
      ((descend72NormCurveN7 a).map (residue R)).map φ = T • W ∧
      T⁻¹ • ((descend72NormCurveN7 a).map (residue R)).map φ = W ∧
      (descend72NormCurveN7 a).IsElliptic ∧
      ∀ x y : R, i y ^ 2 = ∑ m, c m * descend72NormRowN7 (i x) (i y) m →
        (descend72NormCurveN7 a).toAffine.Equation (a 5 * x) (a 5 * y) ∧
        (descend72NormCurveN7 (residue R ∘ a)).toAffine.Equation
          (residue R (a 5) * residue R x) (residue R (a 5) * residue R y) := by
  obtain ⟨a, h, h5, points⟩ :=
    descend72NormUnitLeading23 i inj X Y ind c eq s j hj u compat ht A B C ha hb hc generic
  obtain ⟨z, hz⟩ := (h5.map (residue R)).map φ
  obtain ⟨forward, backward, ell⟩ :=
    descend72NormChange23 a φ W ⟨z, r, v, w⟩ (change a h z hz)
  exact ⟨a, ⟨z, r, v, w⟩, h, h5, hz, rfl, rfl, rfl, forward, backward, ell, points⟩

#print axioms descend72NormUnitChange23
end Q484.CrystalFull
