import Q484.Crystal.ExceptionNeroCoordinatePreimage

namespace Q484.Crystal

/-- A single coefficient vector is used on every standard column.
Only the witnesses in the target range may depend on the column. -/
theorem exceptionNeroModeGround {L K D R H J : Type} [Field L] [Field K]
    [Algebra L K] [Fintype D] [Fintype R] [Fintype J]
    (ι : (D → L) →ₗ[L] (D → K)) (κ : (J → L) →ₗ[L] (J → K))
    (hi : ∀ v i, ι v i = algebraMap L K (v i))
    (hk : ∀ v j, κ v j = algebraMap L K (v j))
    (T : R → (D → K) →ₗ[K] (H → K)) (t : R → (D → L) →ₗ[L] (H → L))
    (B : (J → K) →ₗ[K] (H → K)) (b : (J → L) →ₗ[L] (H → L))
    (ht : ∀ r v h, T r (ι v) h = algebraMap L K (t r v h))
    (hb : ∀ v h, B (κ v) h = algebraMap L K (b v h)) :
    Submodule.span K (ι '' {v | ∀ r, t r v ∈ LinearMap.range b}) =
      ⨅ r, (LinearMap.range B).comap (T r) := by
  classical
  let Kcols : ((R × J) → L) →ₗ[L] ((R × J) → K) :=
    LinearMap.pi fun p => (Algebra.linearMap L K).comp (LinearMap.proj p)
  let TK : (D → K) →ₗ[K] ((R × H) → K) :=
    LinearMap.pi fun p => (LinearMap.proj p.2).comp (T p.1)
  let tL : (D → L) →ₗ[L] ((R × H) → L) :=
    LinearMap.pi fun p => (LinearMap.proj p.2).comp (t p.1)
  let BK : ((R × J) → K) →ₗ[K] ((R × H) → K) :=
    LinearMap.pi fun p => ((LinearMap.proj p.2).comp B).comp
      (LinearMap.pi fun j => LinearMap.proj (p.1,j))
  let bL : ((R × J) → L) →ₗ[L] ((R × H) → L) :=
    LinearMap.pi fun p => ((LinearMap.proj p.2).comp b).comp
      (LinearMap.pi fun j => LinearMap.proj (p.1,j))
  have compat (v : R × J → L) (p : R × H) :
      BK (Kcols v) p = algebraMap L K (bL v p) := by
    have eq : (fun j => Kcols v (p.1,j)) = κ (fun j => v (p.1,j)) := by
      funext j
      rw [hk]
      rfl
    change B (fun j => Kcols v (p.1,j)) p.2 = _
    rw [eq,hb]
    rfl
  have ground : {v | ∀ r, t r v ∈ LinearMap.range b} =
      ((LinearMap.range bL).comap tL : Set (D → L)) := by
    ext v
    constructor
    · intro h
      change ∀ r, ∃ y, b y = t r v at h
      choose y hy using h
      refine ⟨fun p => y p.1 p.2, ?_⟩
      funext p
      exact congrFun (hy p.1) p.2
    · rintro ⟨y,hy⟩ r
      exact ⟨fun j => y (r,j), funext fun h => congrFun hy (r,h)⟩
  rw [ground, exceptionNeroCoordinatePreimage ι Kcols hi (fun _ _ => rfl)
    TK tL BK bL (fun v p => ht p.1 v p.2) compat]
  ext v
  rw [Submodule.mem_iInf]
  constructor
  · rintro ⟨y,hy⟩ r
    exact ⟨fun j => y (r,j), funext fun h => congrFun hy (r,h)⟩
  · intro h
    change ∀ r, ∃ y, B y = T r v at h
    choose y hy using h
    refine ⟨fun p => y p.1 p.2, ?_⟩
    funext p
    exact congrFun (hy p.1) p.2

#print axioms exceptionNeroModeGround
end Q484.Crystal
