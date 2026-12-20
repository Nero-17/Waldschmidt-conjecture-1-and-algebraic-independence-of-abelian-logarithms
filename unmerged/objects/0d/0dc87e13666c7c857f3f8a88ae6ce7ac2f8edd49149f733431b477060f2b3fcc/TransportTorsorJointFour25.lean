import Q484.CrystalFull.TransportTorsorJointShared25
import Q484.Crystal.ExceptionNeroFirstFourCommon
namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
universe u
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency true

def firstFourEval25 {k : Type u} [Field k] (Y : WeierstrassCurve.Affine k)
    (B : pdInfinityRing Y) (E D : Y.CoordinateRing) (v : Fin 4 → MvPolynomial (Fin 2) k) : Prop :=
  eval₂ (algebraMap k (pdInfinityRing Y)) ![traceFrobT Y,traceFrobZ Y] (v 0) = traceFrobZ Y ∧
  eval₂ (algebraMap k (pdInfinityRing Y)) ![traceFrobT Y,traceFrobZ Y] (v 1) = B ∧
  eval₂ (algebraMap k Y.CoordinateRing) ![traceFrobX Y,traceFrobY Y] (v 2) = traceFrobY Y * E ∧
  eval₂ (algebraMap k Y.CoordinateRing) ![traceFrobX Y,traceFrobY Y] (v 3) = D

theorem firstJointFour25 {O O₂ k κ : Type u} [CommRing O] [CommRing O₂] [Field k] [Field κ]
    [Algebra O κ] [Algebra O₂ κ] [Algebra k κ]
    (X : WeierstrassCurve.Affine O) (X₂ : WeierstrassCurve.Affine O₂)
    (Y : WeierstrassCurve.Affine k) (B : pdInfinityRing Y) (E D : Y.CoordinateRing)
    (b : pdInfinityRing X) (e d : X.CoordinateRing)
    (b₂ : pdInfinityRing X₂) (e₂ d₂ : X₂.CoordinateRing)
    (eq : X.map (algebraMap O κ) = Y.map (algebraMap k κ))
    (eq₂ : X₂.map (algebraMap O₂ κ) = Y.map (algebraMap k κ))
    (hb : HEq ((traceCurveExtension X κ).infinity b) ((traceCurveExtension Y κ).infinity B))
    (he : HEq ((traceCurveExtension X κ).affine e) ((traceCurveExtension Y κ).affine E))
    (hd : HEq ((traceCurveExtension X κ).affine d) ((traceCurveExtension Y κ).affine D))
    (joint : HEq ((traceCurveExtension X κ).infinity b) ((traceCurveExtension X₂ κ).infinity b₂) ∧
      HEq ((traceCurveExtension X κ).affine e) ((traceCurveExtension X₂ κ).affine e₂) ∧
      HEq ((traceCurveExtension X κ).affine d) ((traceCurveExtension X₂ κ).affine d₂)) :
    ∃ v : Fin 4 → MvPolynomial (Fin 2) k, firstFourEval25 Y B E D v ∧
      firstFourEval25 (X.map (algebraMap O κ)) ((traceCurveExtension X κ).infinity b)
        ((traceCurveExtension X κ).affine e) ((traceCurveExtension X κ).affine d)
        (fun i => map (algebraMap k κ) (v i)) ∧
      firstFourEval25 (X₂.map (algebraMap O₂ κ)) ((traceCurveExtension X₂ κ).infinity b₂)
        ((traceCurveExtension X₂ κ).affine e₂) ((traceCurveExtension X₂ κ).affine d₂)
        (fun i => map (algebraMap k κ) (v i)) := by
  obtain ⟨p₀,h₀⟩ := transport_plane_infinity Y (traceFrobZ Y)
  obtain ⟨p₁,h₁⟩ := transport_plane_infinity Y B
  obtain ⟨p₂,h₂⟩ := transport_plane_affine Y (traceFrobY Y * E)
  obtain ⟨p₃,h₃⟩ := transport_plane_affine Y D
  have aux (W : WeierstrassCurve.Affine κ) (x : pdInfinityRing W) (y z : W.CoordinateRing)
      (hw : W = Y.map (algebraMap k κ)) (bx : HEq x ((traceCurveExtension Y κ).infinity B))
      (ey : HEq y ((traceCurveExtension Y κ).affine E)) (dz : HEq z ((traceCurveExtension Y κ).affine D)) :
      firstFourEval25 W x y z (fun i => map (algebraMap k κ) (![p₀,p₁,p₂,p₃] i)) := by
    subst W
    rw [eq_of_heq bx,eq_of_heq ey,eq_of_heq dz]
    refine ⟨?_,?_,?_,?_⟩
    · exact (transport_plane_infinity_base κ Y p₀).symm.trans
        ((congrArg (traceCurveExtension Y κ).infinity h₀).trans (traceCurveExtension Y κ).z)
    · exact (transport_plane_infinity_base κ Y p₁).symm.trans (congrArg (traceCurveExtension Y κ).infinity h₁)
    · exact (transport_plane_affine_base κ Y p₂).symm.trans
        ((congrArg (traceCurveExtension Y κ).affine h₂).trans (by rw [map_mul,(traceCurveExtension Y κ).y]))
    · exact (transport_plane_affine_base κ Y p₃).symm.trans (congrArg (traceCurveExtension Y κ).affine h₃)
  exact ⟨![p₀,p₁,p₂,p₃],⟨h₀,h₁,h₂,h₃⟩,aux _ _ _ _ eq hb he hd,
    aux _ _ _ _ eq₂ (joint.1.symm.trans hb) (joint.2.1.symm.trans he) (joint.2.2.symm.trans hd)⟩
#print axioms firstJointFour25
end Q484.Crystal.NeroFirstCopy
