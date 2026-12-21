import Q484.CrystalFull.TransportTorsorJointEvalSource29
import Q484.CrystalFull.TransportTorsorJointImages29

namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial

theorem firstJointEvalBridge31 {k κ A : Type*} [Field k] [Field κ] [Algebra k κ] [CommRing A]
    (Y Z C : WeierstrassCurve.Affine κ) (hy : Y = C) (hz : Z = C)
    (b : pdInfinityRing Y) (e d : Y.CoordinateRing)
    (b' : pdInfinityRing Z) (e' d' : Z.CoordinateRing)
    (v : Fin 4 → MvPolynomial (Fin 2) k)
    (h : firstFourEval25 Y b e d (fun i => map (algebraMap k κ) (v i)))
    (h' : firstFourEval25 Z b' e' d' (fun i => map (algebraMap k κ) (v i)))
    (f : C.CoordinateRing →+* A) (s : pdInfinityRing C →+* A) :
    s (hy ▸ b : pdInfinityRing C) = s (hz ▸ b' : pdInfinityRing C) ∧
    f (traceFrobY C * (hy ▸ e : C.CoordinateRing)) =
      f (traceFrobY C * (hz ▸ e' : C.CoordinateRing)) ∧
    f (hy ▸ d : C.CoordinateRing) = f (hz ▸ d' : C.CoordinateRing) := by
  subst Y
  subst Z
  exact firstJointImages29 C C b e d b' e' d' v h h' f f s s
    (fun _ => rfl) (fun _ => rfl) rfl rfl rfl rfl

#print axioms firstJointEvalBridge31
end Q484.Crystal.NeroFirstCopy
