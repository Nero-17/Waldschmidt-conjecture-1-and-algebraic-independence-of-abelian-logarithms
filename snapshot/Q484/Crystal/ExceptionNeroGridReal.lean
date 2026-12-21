import Q484.Crystal.ExceptionNeroGridActionRead

namespace Q484.Crystal
noncomputable section
variable {I : Type} {n : ℕ}

def neroGridConj (g : I → NeroSL ℂ) (i : I) : NeroSL ℂ :=
  ⟨(g i).val.map (starRingEnd ℂ), by
    have h := congrArg (starRingEnd ℂ) (g i).property
    simpa only [Matrix.det_fin_two, Matrix.map_apply, map_sub, map_mul, map_one] using h⟩

def neroGridJ : NeroSL ℂ :=
  ⟨!![0,1;-1,0], by simp [Matrix.det_fin_two]⟩

variable (port : Fin n → I) (φ : ((Fin n → Fin 2) → ℂ) →ₗ[ℂ] ℂ)

theorem exceptionNeroGridConj (g : I → NeroSL ℂ) (x : (Fin n → Fin 2) → ℂ) :
    (fun r => star (neroGridAction port (neroGridConj g) x r)) =
      neroGridAction port g (fun r => star (x r)) := by
  funext r
  change (starRingEnd ℂ) ((neroGridMatrix port (neroGridConj g)).mulVec x r) =
    (neroGridMatrix port g).mulVec (fun t => star (x t)) r
  simp only [Matrix.mulVec, dotProduct, neroGridMatrix_apply, neroGridConj,
    Matrix.map_apply, map_sum, map_mul, map_prod]
  refine Finset.sum_congr rfl fun t _ => ?_
  apply congrArg (fun a : ℂ => a * star (x t))
  exact Finset.prod_congr rfl fun j _ => star_star _

theorem exceptionNeroGridFixed (J : I → NeroSL ℂ)
    (fixed : ∀ r, star (φ (neroGridAction port J (Pi.single r 1))) = φ (Pi.single r 1))
    (x : (Fin n → Fin 2) → ℂ) :
    star (φ (neroGridAction port J x)) = φ (fun r => star (x r)) := by
  have expand (f : ((Fin n → Fin 2) → ℂ) →ₗ[ℂ] ℂ) (w : (Fin n → Fin 2) → ℂ) :
      f w = ∑ r, w r * f (Pi.single r 1) := by
    have hu : (∑ r, w r • (Pi.single r 1 : (Fin n → Fin 2) → ℂ)) = w := by
      ext r
      simp [Finset.sum_apply, Pi.single_apply]
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg f hu.symm
  change (starRingEnd ℂ) ((φ.comp (neroGridAction port J)) x) = _
  rw [expand (φ.comp (neroGridAction port J)) x, expand φ (fun r => star (x r)), map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, LinearMap.comp_apply]
  exact congrArg (fun a => star (x r) * a) (fixed r)

theorem exceptionNeroGridReal [Finite I]
    (nodes : I × Fin 5 → Fin (5*n+1) ↪ ℂ)
    (J : I → NeroSL ℂ)
    (fixed : ∀ r, star (φ (neroGridAction port J (Pi.single r 1))) = φ (Pi.single r 1))
    (x : (Fin n → Fin 2) → ℂ)
    (hx : x ∈ LinearMap.ker (neroGridReadout n nodes (neroGridAction port) φ)) :
    (fun r => star (x r)) ∈ LinearMap.ker (neroGridReadout n nodes (neroGridAction port) φ) := by
  refine exceptionNeroGridStar n nodes (neroGridAction port) φ
    (exceptionNeroGridActionRead port φ) (fun v r => star (v r))
    (fun g => neroGridMul J (neroGridConj g)) ?_ x hx
  intro g v
  rw [← exceptionNeroGridAction, exceptionNeroGridFixed port φ J fixed,
    exceptionNeroGridConj]

#print axioms exceptionNeroGridReal
end
end Q484.Crystal
