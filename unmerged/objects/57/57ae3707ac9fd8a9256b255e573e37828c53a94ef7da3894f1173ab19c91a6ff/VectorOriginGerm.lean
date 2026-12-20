import Q484.HeightFull.VectorChordAnalytic
namespace Q484.HeightFull
open MvPolynomial Filter Topology

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] [Algebra K ℂ]

theorem vectorOriginGerm (s w k : R) (ev : ℂ → R →ₐ[K] ℂ)
    (hs : AnalyticAt ℂ (fun z => ev z s) 0)
    (hw : AnalyticAt ℂ (fun z => ev z w) 0)
    (hk : AnalyticAt ℂ (fun z => ev z k) 0)
    (g : R) (hg : g ∈ Algebra.adjoin K ({s,w,k} : Set R)) :
    AnalyticAt ℂ (fun z => ev z g) 0 := by
  let v : Fin 3 → R := ![s,w,k]
  have hm : Algebra.adjoin K ({s,w,k} : Set R) ≤ (aeval v : MvPolynomial (Fin 3) K →ₐ[K] R).range := by
    apply Algebra.adjoin_le
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨X 0,aeval_X v 0⟩
    · exact ⟨X 1,aeval_X v 1⟩
    · exact ⟨X 2,aeval_X v 2⟩
  obtain ⟨P,rfl⟩ := hm hg
  have he (z : ℂ) : ev z (aeval v P) = aeval (fun j => ev z (v j)) P := by
    have h : (ev z).comp (aeval v) = (aeval (fun j => ev z (v j)) :
        MvPolynomial (Fin 3) K →ₐ[K] ℂ) := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [AlgHom.comp_apply,aeval_X,aeval_X]
    exact DFunLike.congr_fun h P
  change AnalyticAt ℂ (fun z => ev z (aeval v P)) 0
  rw [show (fun z => ev z (aeval v P)) = (fun z => aeval (fun j => ev z (v j)) P) from funext he]
  apply vectorChordPolynomial P (fun z j => ev z (v j))
  intro j
  fin_cases j
  · exact hs
  · exact hw
  · exact hk

theorem vectorOriginGermChart (s w k : R) (ev : ℂ → R →ₐ[K] ℂ)
    (a₄ a₆ : ℂ) (hs : AnalyticAt ℂ (fun z => ev z s) 0)
    (hw : AnalyticAt ℂ (fun z => ev z w) 0) (hw0 : ev 0 w = 0)
    (hk : ∀ᶠ z in 𝓝 (0 : ℂ), ev z k =
      (1 - a₄ * ev z s * ev z w - a₆ * (ev z w)^2)⁻¹)
    (gen : Algebra.adjoin K ({s,w,k} : Set R) = ⊤) (g : R) :
    AnalyticAt ℂ (fun z => ev z g) 0 := by
  refine vectorOriginGerm s w k ev hs hw ?_ g (by rw [gen]; trivial)
  have ha : AnalyticAt ℂ (fun z => 1 - a₄ * ev z s * ev z w - a₆ * (ev z w)^2) 0 :=
    (analyticAt_const.sub ((analyticAt_const.mul hs).mul hw)).sub (analyticAt_const.mul (hw.pow 2))
  exact (ha.inv (by simp [hw0])).congr (hk.mono fun _ h => h.symm)

#print axioms vectorOriginGerm
#print axioms vectorOriginGermChart
end Q484.HeightFull
