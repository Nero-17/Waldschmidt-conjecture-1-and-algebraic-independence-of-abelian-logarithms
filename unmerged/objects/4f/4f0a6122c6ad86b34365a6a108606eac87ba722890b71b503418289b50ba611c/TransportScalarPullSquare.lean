import Q484.CrystalFull.TransportGenericSquare
import Q484.Crystal.TraceTransportScalarDifferential
namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R S A B C T : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [CommRing C] [CommRing T] [Algebra R S] [Algebra R A] [Algebra R B]
  [Algebra R C] [Algebra R T] [Algebra S C] [Algebra S T]
  [IsScalarTower R S C] [IsScalarTower R S T]
theorem transport_scalar_pull_square (f : A →ₐ[R] B) (g : C →ₐ[S] T)
    (i : A →ₐ[R] C) (j : B →ₐ[R] T) (e : ∀ x, j (f x) = g (i x))
    (w : KaehlerDifferential R A) :
    traceScalarDifferentialOfMap S j (pdPull f w) = pdPull g (traceScalarDifferentialOfMap S i w) := by
  have hw : w ∈ Submodule.span A (Set.range (D R A)) := by
    rw [span_range_derivation]
    trivial
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,rfl⟩ := hx
    rw [pdPull_D,traceScalarDifferentialOfMap_D,traceScalarDifferentialOfMap_D,pdPull_D,e]
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add,hx,hy]
  | smul a x _ h =>
    rw [pdPull_smul,traceScalarDifferentialOfMap_smul,h,traceScalarDifferentialOfMap_smul,pdPull_smul,e]
#print axioms transport_scalar_pull_square
end Q484.Crystal
