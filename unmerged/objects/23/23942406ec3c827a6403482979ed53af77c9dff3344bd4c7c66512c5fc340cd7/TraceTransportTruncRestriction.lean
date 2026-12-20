import Q484.Crystal.TraceTransportPathBase

namespace Q484.Crystal
open Polynomial KaehlerDifferential

variable {R A A' B C : Type*} [CommRing R] [CommRing A] [CommRing A']
  [CommRing B] [CommRing C] [Algebra R A] [Algebra R A'] [Algebra R B]
  [Algebra R C] [Algebra B C] [IsScalarTower R B C]
  {I : Ideal A} {J : Ideal A'} (h : DividedPowers I) (k : DividedPowers J)
  {N : ℕ} (pos : 0 < N) (hN : (N : A) = 0) (hN' : (N : A') = 0)

theorem trace_trunc_form_restrict (u : C →ₐ[R] AdjoinRoot (X^N : A[X])) (w : Ω[B⁄R]) :
    traceTruncForm hN (u.comp (IsScalarTower.toAlgHom R B C)) w =
      traceTruncForm hN u (KaehlerDifferential.map R R B C w) := by
  refine kahler_add_ext (traceTruncForm hN (u.comp (IsScalarTower.toAlgHom R B C)))
    ((traceTruncForm hN u).comp ((KaehlerDifferential.map R R B C).restrictScalars R)) ?_ w
  intro x y
  change traceTruncForm hN (u.comp (IsScalarTower.toAlgHom R B C)) (x • D R B y) =
    traceTruncForm hN u (KaehlerDifferential.map R R B C (x • D R B y))
  rw [trace_trunc_form_pair, map_smul, KaehlerDifferential.map_D,
    ← algebraMap_smul C x, trace_trunc_form_pair]
  rfl

theorem trace_path_integral_restrict (u : C →ₐ[R] AdjoinRoot (X^N : A[X]))
    (s t : A) (w : Ω[B⁄R]) :
    tracePathIntegral h pos hN (u.comp (IsScalarTower.toAlgHom R B C)) s t w =
      tracePathIntegral h pos hN u s t (KaehlerDifferential.map R R B C w) := by
  simp only [tracePathIntegral, LinearMap.comp_apply, trace_trunc_form_restrict]

theorem trace_path_integral_restrict_base (f : A →ₐ[R] A')
    (g : AdjoinRoot (X^N : A[X]) →ₐ[R] AdjoinRoot (X^N : A'[X]))
    (hf : h.IsDPMorphism k f.toRingHom)
    (hc : ∀ a, g (algebraMap A _ a) = algebraMap A' _ (f a))
    (hx : g (AdjoinRoot.root _) = AdjoinRoot.root _)
    {s t : A} (hs : s ∈ I) (ht : t ∈ I)
    (u : B →ₐ[R] AdjoinRoot (X^N : A[X])) (v : C →ₐ[R] AdjoinRoot (X^N : A'[X]))
    (square : g.comp u = v.comp (IsScalarTower.toAlgHom R B C)) (w : Ω[B⁄R]) :
    f (tracePathIntegral h pos hN u s t w) =
      tracePathIntegral k pos hN' v (f s) (f t) (KaehlerDifferential.map R R B C w) := by
  rw [trace_path_integral_base h k pos hN hN' f g hf hc hx hs ht, square,
    trace_path_integral_restrict]

end Q484.Crystal
