import Q484.CrystalFull.TransportModelStructure20
import Q484.CrystalFull.TransportModelUnique20
import Q484.CrystalFull.TransportModelRing20
import Q484.CrystalFull.TransportModelEmbed20
namespace Q484.CrystalFull
universe u
set_option maxHeartbeats 1800000
theorem pdDiagonalEnvelope20 {R : Type u} [CommRing R] {I : Ideal R}
    (g : DividedPowers I) (B : Type u) [CommRing B] [Algebra R B] :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra R D)
      (J : Ideal D) (d : DividedPowers J) (a b : B →ₐ[R] D),
    g.IsDPMorphism d (algebraMap R D) ∧ (∀ t, a t - b t ∈ J) ∧
    ∀ (S : Type u) [CommRing S] [Algebra R S] (M : Ideal S) (e : DividedPowers M),
      g.IsDPMorphism e (algebraMap R S) → ∀ l q : B →ₐ[R] S, (∀ t, l t - q t ∈ M) →
        ∃! h : D →ₐ[R] S, d.IsDPMorphism e h.toRingHom ∧ h.comp a = l ∧ h.comp b = q := by
  classical
  have al (r : R) : ∃ t, PDTerm20.value g B t = algebraMap R (PDProduct20 g B) r :=
    ⟨.left (algebraMap R B r), (pdModelLeft20 g B).commutes r⟩
  obtain ⟨D,hD,hA,j,hj,range⟩ := modelRing20 (PDTerm20.value g B) al
    (fun x y => ⟨.add x y,rfl⟩) (fun x y => ⟨.mul x y,rfl⟩)
  letI := hD
  letI := hA
  obtain ⟨a,ha⟩ := modelEmbed20 j hj (pdModelLeft20 g B)
    (fun t => (range _).mpr ⟨.left t,rfl⟩)
  obtain ⟨b,hb⟩ := modelEmbed20 j hj (pdModelRight20 g B)
    (fun t => (range _).mpr ⟨.right t,rfl⟩)
  obtain ⟨J,d,mem,ev,base⟩ := pdModelStructure20 g j hj range
  refine ⟨D,hD,hA,J,d,a,b,base,?_,?_⟩
  · intro t
    apply (mem _).mpr
    intro m
    rw [map_sub,ha,hb]
    exact m.agree t
  intro S hS hR M e he l q hlq
  let m : PDTest20 g B := { S := S, M := M, d := e, base := he, l := l, q := q, agree := hlq }
  refine ⟨(pdModelEval20 g B m).comp j,⟨ev m,?_,?_⟩,?_⟩
  · apply AlgHom.ext
    intro x
    exact congrFun (ha x) m
  · apply AlgHom.ext
    intro x
    exact congrFun (hb x) m
  · rintro f ⟨hf,fa,fb⟩
    exact pdModelUnique20 g j hj range a b ha hb d mem ev m f hf fa fb
#print axioms pdDiagonalEnvelope20
end Q484.CrystalFull
