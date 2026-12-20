import Q484.CrystalFull.TransportTorsorJointCurve26

namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
universe u
set_option maxHeartbeats 5000000

theorem firstJointPreimage27 {O F κ : Type u} [CommRing O] [Field F] [Field κ]
    [Algebra O κ] (ρ : O →+* F) (ι : F →+* κ)
    (hρ : algebraMap O κ = ι.comp ρ) (k : Subfield κ)
    (onto : Function.Surjective (transportPreimageMap (ι.comp ρ) k))
    (v : Fin 4 → MvPolynomial (Fin 2) k) :
    ∃ P : Fin 4 → MvPolynomial (Fin 2) (transportPreimage (ι.comp ρ) k),
      ∀ i, map (transportPreimageMap (ι.comp ρ) k) (P i) = v i ∧
        map (algebraMap O κ) (map (transportPreimage (ι.comp ρ) k).subtype (P i)) =
          map (algebraMap k κ) (v i) ∧
        ∀ (A : Type u) [CommRing A] (q : O →+* A),
          (∀ d : Fin 2 →₀ ℕ,
            (map q (map (transportPreimage (ι.comp ρ) k).subtype (P i))).coeff d =
              q (((P i).coeff d).val)) ∧
          ∀ (red : A →+* κ), red.comp q = algebraMap O κ →
            map red (map q (map (transportPreimage (ι.comp ρ) k).subtype (P i))) =
              map (algebraMap k κ) (v i) := by
  obtain ⟨P,hP⟩ := firstResidueCompat (transportPreimageMap (ι.comp ρ) k) onto
    (transportPreimage (ι.comp ρ) k).subtype (algebraMap O κ) (algebraMap k κ)
    (by intro x; rw [hρ]; rfl) v
  refine ⟨P,fun i => ⟨(hP i).1,(hP i).2,?_⟩⟩
  intro A _ q
  constructor
  · intro d
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    rfl
  · intro red hred
    rw [MvPolynomial.map_map, hred]
    exact (hP i).2

theorem firstJointCurvePreimage27 {O O₂ F κ : Type u} [CommRing O] [CommRing O₂]
    [Field F] [Field κ] [Algebra O κ] [Algebra O₂ κ]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]
    (ρ : O →+* F) (sur : Function.Surjective ρ) (ι : F →+* κ)
    (hρ : algebraMap O κ = ι.comp ρ) (s : Finset O) (ζ : F)
    (X : WeierstrassCurve.Affine O) (X₂ : WeierstrassCurve.Affine O₂)
    (b : pdInfinityRing X) (e d : X.CoordinateRing)
    (b₂ : pdInfinityRing X₂) (e₂ d₂ : X₂.CoordinateRing)
    (heq : X.map (algebraMap O κ) = X₂.map (algebraMap O₂ κ))
    (hne : (X.map (algebraMap O κ)).Δ ≠ 0)
    (joint : HEq ((traceCurveExtension X κ).infinity b) ((traceCurveExtension X₂ κ).infinity b₂) ∧
      HEq ((traceCurveExtension X κ).affine e) ((traceCurveExtension X₂ κ).affine e₂) ∧
      HEq ((traceCurveExtension X κ).affine d) ((traceCurveExtension X₂ κ).affine d₂)) :
    ∃ k : Subfield κ, Finite k ∧ Function.Surjective (transportPreimageMap (ι.comp ρ) k) ∧
      (∀ x ∈ s, x ∈ transportPreimage (ι.comp ρ) k) ∧ ι ζ ∈ k ∧
      ∃ (Y : WeierstrassCurve.Affine k), Y.IsElliptic ∧
      X.map (algebraMap O κ) = Y.map (algebraMap k κ) ∧
      X₂.map (algebraMap O₂ κ) = Y.map (algebraMap k κ) ∧
      ∃ (B : pdInfinityRing Y) (E D : Y.CoordinateRing)
        (v : Fin 4 → MvPolynomial (Fin 2) k)
        (P : Fin 4 → MvPolynomial (Fin 2) (transportPreimage (ι.comp ρ) k)),
      firstFourEval25 Y B E D v ∧
      firstFourEval25 (X.map (algebraMap O κ)) ((traceCurveExtension X κ).infinity b)
        ((traceCurveExtension X κ).affine e) ((traceCurveExtension X κ).affine d)
        (fun i => map (algebraMap k κ) (v i)) ∧
      firstFourEval25 (X₂.map (algebraMap O₂ κ)) ((traceCurveExtension X₂ κ).infinity b₂)
        ((traceCurveExtension X₂ κ).affine e₂) ((traceCurveExtension X₂ κ).affine d₂)
        (fun i => map (algebraMap k κ) (v i)) ∧
      ∀ i, map (transportPreimageMap (ι.comp ρ) k) (P i) = v i ∧
        map (algebraMap O κ) (map (transportPreimage (ι.comp ρ) k).subtype (P i)) =
          map (algebraMap k κ) (v i) ∧
        ∀ (A : Type u) [CommRing A] (q : O →+* A),
          (∀ m : Fin 2 →₀ ℕ,
            (map q (map (transportPreimage (ι.comp ρ) k).subtype (P i))).coeff m =
              q (((P i).coeff m).val)) ∧
          ∀ (red : A →+* κ), red.comp q = algebraMap O κ →
            map red (map q (map (transportPreimage (ι.comp ρ) k).subtype (P i))) =
              map (algebraMap k κ) (v i) := by
  obtain ⟨k,fin,onto,hs,hζ,Y,hY,hX,hX₂,B,E,D,v,hv,h₁,h₂⟩ :=
    firstJointCurve26 (p:=p) ρ sur ι hρ s ζ X X₂ b e d b₂ e₂ d₂ heq hne joint
  obtain ⟨P,hP⟩ := firstJointPreimage27 ρ ι hρ k onto v
  exact ⟨k,fin,onto,hs,hζ,Y,hY,hX,hX₂,B,E,D,v,P,hv,h₁,h₂,hP⟩

#print axioms firstJointPreimage27
#print axioms firstJointCurvePreimage27
end Q484.Crystal.NeroFirstCopy


