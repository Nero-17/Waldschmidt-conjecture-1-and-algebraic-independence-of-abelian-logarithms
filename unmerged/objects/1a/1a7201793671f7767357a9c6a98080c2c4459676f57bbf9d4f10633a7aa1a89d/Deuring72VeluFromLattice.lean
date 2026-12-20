import Q484.CrystalFull.Deuring72VeluComplex
import Q484.CrystalFull.Deuring72VeluModel
import Q484.MixedSlots.ThreeShiftMapCosets
import Q484.MixedSlots.ThreeShiftWide
namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine IsLocalRing
open Q484.MixedSlots
open scoped PeriodPair
set_option maxHeartbeats 1800000

theorem deuring72_velu_from_lattice {R K G : Type} [AddCommGroup G] [CommRing R] [IsLocalRing R] [Field K] [DecidableEq K]
    [DecidableEq (ResidueField R)] [Infinite (ResidueField R)] [IsAlgClosed (ResidueField R)]
    (i : R →+* K) (inj : Function.Injective i) (E : WeierstrassCurve K) [E.IsElliptic]
    (V W : WeierstrassCurve (ResidueField R)) [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.toAffine.FunctionField] [DecidableEq W.toAffine.FunctionField]
    (r : E.toAffine.Point →+ V.toAffine.Point) (hr : TracePointResidue i (residue R) E V r)
    (sr : Function.Surjective r)
    (A : TraceAtlas V.toAffine) (B : TraceAtlas W.toAffine) (φ : V.toAffine.Point →+ W.toAffine.Point)
    (sφ : Function.Surjective φ) [Fintype (Multiplicative φ.ker)] [Finite φ.ker]
    (pull : W.toAffine.FunctionField →ₐ[ResidueField R] V.toAffine.FunctionField) (ev : tracePullEval A φ pull)
    (degree : letI := pull.toRingHom.toAlgebra;
      Module.finrank W.toAffine.FunctionField V.toAffine.FunctionField = Nat.card φ.ker)
    (H : AddSubgroup E.toAffine.Point) [Fintype H] [DecidableEq H]
    (f : H ≃+ φ.ker) (hf : ∀ x, (f x).val = r x.val)
    (j : K →+* ℂ) (a₂ : R) (L : PeriodPair) (exp : ℂ →+ G) (sur : Function.Surjective exp)
    (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice)
    (ι : E.toAffine.Point →+ G) (injι : Function.Injective ι)
    (coord : ∀ P : E.toAffine.Point, P ≠ 0 → ∀ z : ℂ, exp z = ι P →
      j (affineCoords E.toAffine P false) = ℘[L] z - j (i a₂)/3 ∧
      j (affineCoords E.toAffine P true) = ℘'[L] z / 2) :
    let X := fun P : E.toAffine.Point =>
      (∑ h : H, affineCoords E.toAffine (P+h.val) false) -
        ∑ h ∈ Finset.univ.erase (0:H), affineCoords E.toAffine h.val false
    let Y := fun P : E.toAffine.Point => ∑ h : H, affineCoords E.toAffine (P+h.val) true
    ∃ L' : PeriodPair, (∀ z, exp z ∈ H.map ι ↔ z ∈ L'.lattice) ∧
      ∃ u v : R, j (i u) = j (i a₂)^2/3-L'.g₂/4 ∧
        j (i v) = j (i a₂)^3/27-L'.g₂*j (i a₂)/12-L'.g₃/4 ∧
      ∀ P, φ (r P) ≠ 0 → ∃ x y : R, i x = X P ∧ i y = Y P ∧
        residue R y ^ 2 = residue R x ^ 3 + residue R a₂ * residue R x ^ 2 +
          residue R u * residue R x + residue R v := by
  intro X Y
  classical
  haveI : Finite (H.map ι) := by
    apply Finite.of_surjective (fun h : H => (⟨ι h.val,h.val,h.property,rfl⟩ : H.map ι))
    intro t
    obtain ⟨p,hp,he⟩ := t.property
    exact ⟨⟨p,hp⟩,Subtype.ext he⟩
  obtain ⟨L',wide⟩ := threeShiftWide L exp ker (H.map ι)
  choose rep hrep using fun h : H => sur (ι h.val)
  obtain ⟨e,he⟩ := threeShiftMapCosets L L' exp ker H ι injι wide rep hrep
  have eq := deuring72_velu_complex j (fun P => affineCoords E.toAffine P false)
    (fun P => affineCoords E.toAffine P true) (j (i a₂)) L L' exp sur ker ι injι
    coord H wide rep hrep e he
  exact ⟨L',wide,deuring72_velu_model i inj E V W r hr sr A B φ sφ pull ev degree H f hf
    j a₂ _ _ eq⟩

#print axioms deuring72_velu_from_lattice
end Q484.CrystalFull
