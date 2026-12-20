import Q484.FourierCut.Holomorphic

namespace Q484.Mixed
open Q484.FourierCut
variable {F T : Type} [Field F] [Fintype T] {d : ℕ}

noncomputable def torusJet (y : T → Fˣ) (a : T → ℤ) (w : Fin d → F)
    (k : Fin d → ℕ) : F :=
  (∏ t, (y t : F) ^ a t) * ∏ i, ((w i) ^ k i / ((k i).factorial : F))

theorem torusWordDeriv (v : Fin d → Fin d → ℂ) (l : List (Fin d))
    (c : ℂ) (L : (Fin d → ℂ) →L[ℂ] ℂ) :
    holoWordDeriv v l (fun z => c * Complex.exp (L z)) =
      fun z => (c * (l.map (fun i => L (v i))).prod) * Complex.exp (L z) := by
  induction l with
  | nil => funext z; simp [holoWordDeriv]
  | cons i l ih =>
    funext z
    rw [holoWordDeriv, ih, List.map_cons, List.prod_cons]
    let b := c * (l.map (fun j => L (v j))).prod
    have hd : HasFDerivAt (fun x => b * Complex.exp (L x))
        (b • (Complex.exp (L z) • L)) z := L.hasFDerivAt.cexp.const_smul b
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, b]
    ring

theorem torusJet_holo (τ : F →+* ℂ) (y : T → Fˣ) (a : T → ℤ) (w : Fin d → F)
    (v : Fin d → Fin d → ℂ) (c : ℂ) (L : (Fin d → ℂ) →L[ℂ] ℂ) (x : Fin d → ℂ)
    (hy : (∏ t, τ (y t : F) ^ a t) = c * Complex.exp (L x))
    (hw : ∀ i, τ (w i) = L (v i)) (k : Fin d → ℕ) :
    τ (torusJet y a w k) =
      holoMultiDeriv v k (fun z => c * Complex.exp (L z)) x / ∏ i, ((k i).factorial : ℂ) := by
  simp only [torusJet, map_mul, map_prod, map_zpow₀, map_div₀, map_pow, map_natCast,
    hy, hw, Finset.prod_div_distrib, holoMultiDeriv, torusWordDeriv, List.map_flatten,
    List.prod_flatten, List.map_ofFn, Function.comp_def, List.prod_ofFn, List.map_replicate,
    List.prod_replicate]
  ring

end Q484.Mixed
