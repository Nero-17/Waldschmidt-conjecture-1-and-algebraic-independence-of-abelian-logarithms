import Q484.CrystalFull.JetModelFive
import Q484.CrystalFull.JetModelUniversal
import Q484.Crystal.TraceTransportIntegralEval

namespace Q484.CrystalFull
open Q484.Crystal MvPowerSeries
variable {R F K S : Type*} [CommRing R] [CommRing S] [NormedField K]
    [CompleteSpace K] [IsUltrametricDist K] [Field F]

theorem jetModelFiber_coord (f : S →+* K) (hf : ∀ x, ‖f x‖ ≤ 1)
    (t : Fin 5 → K) (ht : ∀ i, ‖t i‖ < 1) (s : S) (k : Fin 5) :
    (traceTransportBall K).subtype (traceIntegralEval f hf t ht (C s + X k)) = f s + t k := by
  classical
  rw [map_add,map_add]
  congr 1
  · change traceTransportValue t (MvPowerSeries.map f (C s)) = f s
    rw [MvPowerSeries.map_C]
    exact (trace_transport_constant_sum (f s) t).tsum_eq
  · change traceTransportValue t (MvPowerSeries.map f (X k)) = t k
    rw [MvPowerSeries.map_X,traceTransportValue,tsum_eq_single (Finsupp.single k 1)]
    · simp [traceTransportTerm,coeff_X]
    · intro d hd
      simp [traceTransportTerm,coeff_X,hd]

theorem jetModelFiber_at (φ : F →+* K) (f : S →+* K) (hf : ∀ x, ‖f x‖ ≤ 1)
    (L : WeierstrassCurve S) (C D : Fin 5 → F) (u : K)
    (t : Fin 5 → K) (ht : ∀ i, ‖t i‖ < 1)
    (path : ∀ k, f (jetModelCoeffs L k) + t k = φ (C k) + u * φ (D k)) :
    ((jetModelUniversal L).map (traceIntegralEval f hf t ht)).map (traceTransportBall K).subtype =
      (jetModelFive C D).map ((Polynomial.evalRingHom u).comp (Polynomial.mapRingHom φ)) := by
  ext1 <;> simp only [WeierstrassCurve.map,jetModelUniversal,jetModelFive,jetModelFiber_coord] <;>
    simp <;> rw [mul_comm _ u]
  · exact path 0
  · exact path 1
  · exact path 2
  · exact path 3
  · exact path 4

theorem jetModelFiber (φ : F →+* K) (i : R →+* K) (f : S →+* K) (hf : ∀ x, ‖f x‖ ≤ 1)
    (L : WeierstrassCurve S) (c d : Fin 5 → R) (C D : Fin 5 → F)
    (eqC : φ ∘ C = i ∘ c) (eqD : φ ∘ D = i ∘ d) (u : K)
    (ht : ∀ k, ‖((fun j => i (c j) - f (jetModelCoeffs L j)) + u • (fun j => i (d j))) k‖ < 1) :
    let a := fun k => i (c k) - f (jetModelCoeffs L k)
    let v := fun k => i (d k)
    ((jetModelUniversal L).map (traceIntegralEval f hf (a+u•v) ht)).map (traceTransportBall K).subtype =
      (jetModelFive C D).map ((Polynomial.evalRingHom u).comp (Polynomial.mapRingHom φ)) := by
  intro a v
  apply jetModelFiber_at φ f hf L C D u (a+u•v) ht
  intro k
  change f (jetModelCoeffs L k) + (i (c k) - f (jetModelCoeffs L k) + u * i (d k)) =
    (φ ∘ C) k + u * (φ ∘ D) k
  rw [eqC,eqD,Function.comp_apply,Function.comp_apply]
  ring

theorem jetModelFiber_center (φ : F →+* K) (i : R →+* K) (f : S →+* K) (hf : ∀ x, ‖f x‖ ≤ 1)
    (L : WeierstrassCurve S) (c d : Fin 5 → R) (C D : Fin 5 → F)
    (eqC : φ ∘ C = i ∘ c) (eqD : φ ∘ D = i ∘ d)
    (ht : ∀ k, ‖i (c k) - f (jetModelCoeffs L k)‖ < 1) :
    let a := fun k => i (c k) - f (jetModelCoeffs L k)
    ((jetModelUniversal L).map (traceIntegralEval f hf a ht)).map (traceTransportBall K).subtype =
      (jetModelFive C D).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ)) := by
  intro a
  apply jetModelFiber_at φ f hf L C D 0 a ht
  intro k
  change f (jetModelCoeffs L k) + (i (c k) - f (jetModelCoeffs L k)) =
    (φ ∘ C) k + 0 * (φ ∘ D) k
  rw [eqC,eqD,Function.comp_apply,Function.comp_apply]
  ring

end Q484.CrystalFull
