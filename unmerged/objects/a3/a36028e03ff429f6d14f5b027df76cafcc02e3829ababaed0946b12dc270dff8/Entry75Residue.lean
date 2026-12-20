import Q484.CrystalFull.ResiduePoint
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal
set_option maxHeartbeats 1200000

theorem entry75Residue {k L L' : Type*} [Field k] [Field L] [Field L']
    [DecidableEq L] [DecidableEq L'] (f : k →+* L) (σ : L ≃+* L')
    (V : WeierstrassCurve k) (T : Bool × Bool → MvPolynomial Bool k)
    (Y : WeierstrassCurve L) [Y.IsElliptic] [(Y.map σ.toRingHom).IsElliptic]
    (a : AddMonoid.End Y.toAffine.Point) (eq : V.map f = Y) (nz : a ≠ 0)
    (rep : represents Y (MvPolynomial.map f ∘ T) a) :
    V.map (σ.toRingHom.comp f) = Y.map σ.toRingHom ∧
    ∃ b : AddMonoid.End (Y.map σ.toRingHom).toAffine.Point, b ≠ 0 ∧
      represents (Y.map σ.toRingHom) (MvPolynomial.map (σ.toRingHom.comp f) ∘ T) b ∧
      ∀ x, b (point_conjugacy σ Y x) = point_conjugacy σ Y (a x) := by
  obtain ⟨b,hb,comm⟩ := represents_conjugate_strong σ Y _ a rep
  refine ⟨by rw [← WeierstrassCurve.map_map,eq], b, ?_, ?_, comm⟩
  · intro hz
    apply nz
    ext x
    apply (point_conjugacy σ Y).injective
    rw [← comm, hz]
    change 0 = point_conjugacy σ Y 0
    exact (map_zero _).symm
  · simpa only [Function.comp_def, MvPolynomial.map_map] using hb

#print axioms entry75Residue
theorem entry75ResidueTarget {k L L' : Type*} [Field k] [Field L] [Field L']
    [DecidableEq L] [DecidableEq L'] (f : k →+* L) (σ : L ≃+* L')
    (V : WeierstrassCurve k) (T : Bool × Bool → MvPolynomial Bool k)
    (Y : WeierstrassCurve L) [Y.IsElliptic] (Z : WeierstrassCurve L') [Z.IsElliptic]
    (eqZ : Y.map σ.toRingHom = Z)
    (a : AddMonoid.End Y.toAffine.Point) (eq : V.map f = Y) (nz : a ≠ 0)
    (rep : represents Y (MvPolynomial.map f ∘ T) a) :
    V.map (σ.toRingHom.comp f) = Z ∧
    ∃ b : AddMonoid.End Z.toAffine.Point, b ≠ 0 ∧
      represents Z (MvPolynomial.map (σ.toRingHom.comp f) ∘ T) b ∧
      ∃ e : Y.toAffine.Point ≃+ Z.toAffine.Point,
        (∀ x, b (e x) = e (a x)) ∧
        ∀ x, affineCoords Z.toAffine (e x) = σ.toRingHom ∘ affineCoords Y.toAffine x := by
  subst Z
  obtain ⟨hc,b,hb,hr,comm⟩ := entry75Residue f σ V T Y a eq nz rep
  exact ⟨hc,b,hb,hr,point_conjugacy σ Y,comm,point_conjugacy_coords σ Y⟩

#print axioms entry75ResidueTarget
end Q484.JointCrystal


