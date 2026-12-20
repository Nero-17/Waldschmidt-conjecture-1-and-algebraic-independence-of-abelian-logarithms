import Q484.Crystal.TraceTransportOneCompose
import Q484.Crystal.TraceTransportOverlapCompose
import Q484.Crystal.TraceTransportPathComposeEqual
import Q484.Crystal.PDEnvelope
namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R : Type u} [CommRing R]
variable {B C T U V S X Y Z : Type u}
  [CommRing B] [CommRing C] [CommRing T] [CommRing U] [CommRing V] [CommRing S]
  [CommRing X] [CommRing Y] [CommRing Z]
  [Algebra R B] [Algebra R C] [Algebra R T] [Algebra R U] [Algebra R V] [Algebra R S]
  [Algebra R X] [Algebra R Y] [Algebra R Z]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]
  [Algebra X Z] [Algebra Y Z] [IsScalarTower R X Z] [IsScalarTower R Y Z]
  {L M J H₁ N₁ K L₂ M₂ J₂ : Type*} (P : PrimitiveCover R B C T U V S L M J)
  (Q : PrimitiveCover R U V S X Y Z H₁ N₁ K)


  (H : PrimitiveCover R B C T X Y Z L₂ M₂ J₂)
  {D₀ : Ideal R} {g : DividedPowers D₀} {N : ℕ}

set_option maxHeartbeats 4000000 in
theorem trace_transport_one_real20 (i : L) (j : M) (k : H₁) (m : N₁) (r : L₂) (s : M₂)
    (hP : P.realized g N) (hQ : Q.realized g N) (hH : H.realized g N)
    (left : ∀ x, H.left.f r x = Q.left.f k (P.left.f i x))
    (right : ∀ y, H.right.f s y = Q.right.f m (P.right.f j y))
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    [Algebra W.CoordinateRing T] [IsScalarTower R W.CoordinateRing T]
    [IsLocalization.Away (AdjoinRoot.root W.polynomial) T]
    (b : B) (c : C) [IsLocalization.Away b T] [IsLocalization.Away c T] :
    ∀ z : ((Ω[B⁄R] × Ω[C⁄R]) × T), H.oneMap r s z = (P.compose Q).oneMap (i,k) (j,m) z := by
  obtain ⟨bl,br⟩ := trace_transport_overlap_compose P Q H i j k m r s b c left right
  have hl (w : Ω[B⁄R]) : H.left.pull r w = Q.left.pull k (P.left.pull i w) := by
    refine kahler_add_ext (H.left.pull r) ((Q.left.pull k).comp (P.left.pull i)) ?_ w
    intro x y
    rw [LinearMap.comp_apply,hH.1,hP.1,hQ.1,left,left]
  have hr (w : Ω[C⁄R]) : H.right.pull s w = Q.right.pull m (P.right.pull j w) := by
    refine kahler_add_ext (H.right.pull s) ((Q.right.pull m).comp (P.right.pull j)) ?_ w
    intro x y
    rw [LinearMap.comp_apply,hH.2.1,hP.2.1,hQ.2.1,right,right]
  obtain ⟨I,h,pos,hs,ib,ph,⟨A⟩⟩ := hP.2.2
  obtain ⟨J',d,_,hz,jb,pd,⟨D⟩⟩ := hQ.2.2
  obtain ⟨K',e,_,_,kb,pe,⟨E⟩⟩ := hH.2.2
  have kj : K' = J' := kb.trans jb.symm
  subst kj
  have ed := inducedPD_unique g e d (algebraMap R Z) jb pe pd
  subst e
  have hf : h.IsDPMorphism d (Q.both.f (Q.l k)).toRingHom := by
    apply DividedPowers.IsDPMorphism.of_comp g h d (algebraMap R S)
      (Q.both.f (Q.l k)).toRingHom ib ph
    have eq : (Q.both.f (Q.l k)).toRingHom.comp (algebraMap R S) = algebraMap R Z :=
      RingHom.ext (fun x => (Q.both.f (Q.l k)).commutes x)
    rw [eq]
    exact pd
  intro z
  apply Prod.ext
  · exact Prod.ext (hl _) (hr _)
  · exact congrArg₂ (fun a b : Z => a-b) (bl z.2)
      (A.path_compose_equal D E W (P.l i) (P.r j) (Q.l k) (Q.r m)
        (H.l r) (H.r s) hf bl br (KaehlerDifferential.map R R C T z.1.2))

#print axioms trace_transport_one_real20
end Q484.Crystal
