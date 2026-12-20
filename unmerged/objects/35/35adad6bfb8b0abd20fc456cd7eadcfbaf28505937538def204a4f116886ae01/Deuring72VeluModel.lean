import Q484.CrystalFull.Deuring72VeluInterpolate

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine IsLocalRing
set_option maxHeartbeats 1800000

theorem deuring72_velu_model {R K F : Type} [Field F] [CommRing R] [IsLocalRing R] [Field K] [DecidableEq K]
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
    (j : K →+* F) (a₂ : R) (a₄ a₆ : F) :
    let X := fun P : E.toAffine.Point =>
      (∑ h : H, affineCoords E.toAffine (P+h.val) false) -
        ∑ h ∈ Finset.univ.erase (0:H), affineCoords E.toAffine h.val false
    let Y := fun P : E.toAffine.Point => ∑ h : H, affineCoords E.toAffine (P+h.val) true
    (∀ P, P ∉ H → j (Y P) ^ 2 = j (X P) ^ 3 + j (i a₂) * j (X P) ^ 2 + a₄ * j (X P) + a₆) →
    ∃ u v : R, j (i u) = a₄ ∧ j (i v) = a₆ ∧
      ∀ P, φ (r P) ≠ 0 → ∃ x y : R, i x = X P ∧ i y = Y P ∧
        residue R y ^ 2 = residue R x ^ 3 + residue R a₂ * residue R x ^ 2 +
          residue R u * residue R x + residue R v := by
  intro X Y eq
  obtain ⟨a,b,c,d,e,ha,_,_,coords⟩ :=
    deuring72_velu_integral i (residue R) E V W r hr A B φ pull ev degree H f hf
  have loc (h : H) : ∃ x : R, h ≠ 0 → i x = affineCoords E.toAffine h.val false := by
    by_cases hz : h = 0
    · exact ⟨0,fun hn => (hn hz).elim⟩
    have nz : r h.val ≠ 0 := by
      rw [← hf]
      intro hh
      exact hz (f.injective (by rw [map_zero]; exact Subtype.ext hh))
    obtain ⟨x,_,hx,_⟩ := jetSection_coords i (residue R) E V r hr h.val nz
    exact ⟨x,fun _ => hx⟩
  choose t ht using loc
  let C := ∑ h ∈ Finset.univ.erase (0:H), t h
  have hC : i C = ∑ h ∈ Finset.univ.erase (0:H), affineCoords E.toAffine h.val false := by
    unfold C
    rw [map_sum]
    exact Finset.sum_congr rfl fun h hh => ht h (Finset.mem_erase.mp hh).1
  let equiv : Multiplicative φ.ker ≃ H :=
    { toFun := fun j => f.symm j.toAdd
      invFun := fun h => Multiplicative.ofAdd (f h)
      left_inv := fun j => by simp
      right_inv := fun h => by simp }
  have lift (P : E.toAffine.Point) (hp : φ (r P) ≠ 0) :
      ∃ x y : R, i x = X P ∧ i y = Y P ∧
        residue R x = a * affineCoords W.toAffine (φ (r P)) false + (b - residue R C) := by
    obtain ⟨x,y,hx,hy,hxr,_⟩ := coords P hp
    refine ⟨x-C,y,?_,?_,?_⟩
    · rw [map_sub,hx,hC]
      exact congrArg (fun z => z - ∑ h ∈ Finset.univ.erase (0:H), affineCoords E.toAffine h.val false)
        (equiv.sum_comp (fun h => affineCoords E.toAffine (P+h.val) false))
    · exact hy.trans (equiv.sum_comp (fun h => affineCoords E.toAffine (P+h.val) true))
    · rw [map_sub,hxr,add_sub_assoc]
  have away (P : E.toAffine.Point) (hp : φ (r P) ≠ 0) : P ∉ H := by
    intro h
    apply hp
    exact (congrArg φ (hf ⟨P,h⟩).symm).trans (f ⟨P,h⟩).property
  obtain ⟨u,v,hu,hv,red⟩ := deuring72_velu_interpolate (j.comp i) (j.injective.comp inj) W (φ ∘ r) (sφ.comp sr)
    a (b - residue R C) ha (j ∘ X) (j ∘ Y) (fun P hp => by
      obtain ⟨x,y,hx,hy,hxx⟩ := lift P hp
      exact ⟨x,y,congrArg j hx,congrArg j hy,hxx⟩) a₂ a₄ a₆ (fun P hp => eq P (away P hp))
  refine ⟨u,v,hu,hv,?_⟩
  intro P hp
  obtain ⟨x,y,hx,hy,_⟩ := lift P hp
  exact ⟨x,y,hx,hy,red P hp x y (congrArg j hx) (congrArg j hy)⟩

#print axioms deuring72_velu_model
end Q484.CrystalFull
