import Q484.MixedFull.ProductJet
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth Q484.Arch Q484.Mixed MvPolynomial
open scoped Classical
set_option maxHeartbeats 2800000

theorem threeGridPlaceReadN6 {F K V ι G : Type} [Field F] [Field K] [Algebra F K]
    [DecidableEq G] {d : ℕ} (J : ℕ)
    (values : G → ι → K) (P : (Fin d → ℕ) → MvPolynomial V (MvPolynomial ι F))
    (π : Equiv.Perm G) {L : Type} [Field L] (σ : K →+* L) (x : V → L) :
    let raw := productJet J (fun y j => MvPolynomial.map (eval₂Hom (algebraMap F K) (values y)) (P j))
    ((waveShear (productPerm d J π) raw).map (MvPolynomial.map σ)).map (eval x) =
      productJet J (fun y j => eval₂Hom (eval₂Hom (σ.comp (algebraMap F K))
        (fun i => σ (values (π y) i))) x (P j)) := by
  have coeff (y : G) : σ.comp (eval₂Hom (algebraMap F K) (values y)) =
      eval₂Hom (σ.comp (algebraMap F K)) (fun i => σ (values y i)) := by
    ext <;> simp
  have read (y : G) : (eval x).comp ((MvPolynomial.map σ).comp
      (MvPolynomial.map (eval₂Hom (algebraMap F K) (values y)))) =
      eval₂Hom (eval₂Hom (σ.comp (algebraMap F K)) (fun i => σ (values y i))) x := by
    rw [← coeff]
    ext <;> simp
  intro raw
  ext i j
  simp only [raw, Matrix.map_apply, waveShear, Matrix.submatrix_apply, productPerm,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, productJet, shiftedJet, Matrix.of_apply,
    globalJetOrder, Equiv.coe_fn_mk, Equiv.Perm.one_apply, Equiv.apply_eq_iff_eq]
  by_cases h : i.2 = j.2 ∧ j.1.val ≤ i.1.val <;> simp only [h,if_true,if_false]
  · exact DFunLike.congr_fun (read (π j.2)) _
  · simp

#print axioms threeGridPlaceReadN6
end Q484.ChartPhysical

