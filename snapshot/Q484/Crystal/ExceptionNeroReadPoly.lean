import Q484.Crystal.ExceptionNeroGateRead

namespace Q484.Crystal.NeroFirstCopy
noncomputable section
open MvPolynomial

variable {I J L : Type} [Field L] [Fintype J] {k : ℕ}
    (w : J → Fin k → I × Fin 4) (Φ : J → (Fin k → Fin 2) → L)
    (B : Fin 4 → Matrix (Fin 2) (Fin 2) L) (x : J × (Fin k → Fin 2) → L)

def gateReadPoly : MvPolynomial (I × Fin 2 × Fin 2) L :=
  ∑ j, ∑ a : Fin k → Fin 2, C (Φ j a) *
    ∑ b : Fin k → Fin 2, (∏ t : Fin k,
      ∑ u : Fin 2, C (B (w j t).2 (a t) u) * X ((w j t).1,u,b t)) * C (x (j,b))

theorem gateReadPoly_eval {K : Type} [Field K] (τ : L →+* K)
    (X : I → Matrix (Fin 2) (Fin 2) K) :
    eval₂Hom τ (fun t : I × Fin 2 × Fin 2 => X t.1 t.2.1 t.2.2) (gateReadPoly w Φ B x) =
      ∑ j, ∑ a, τ (Φ j a) * (localTensor w
        (fun l => (B l.2).map τ * X l.1) j).mulVec (fun b => τ (x (j,b))) a := by
  simp [gateReadPoly, localTensor, Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem gateReadPoly_sl [Fintype I] (g : I → NeroSL L) :
    eval₂Hom (RingHom.id L) (fun t : I × Fin 2 × Fin 2 => (g t.1).val t.2.1 t.2.2)
      (gateReadPoly w Φ B x) = gateRead w Φ B x g := by
  have h (i : Fin 4) : (B i).map (RingHom.id L) = B i := by
    ext a b
    rfl
  simpa only [h, RingHom.id_apply, gateRead, LinearMap.coe_mk, AddHom.coe_mk] using
    gateReadPoly_eval w Φ B x (RingHom.id L) (fun i => (g i).val)

#print axioms gateReadPoly_eval
#print axioms gateReadPoly_sl
end
end Q484.Crystal.NeroFirstCopy
