import Q484.JointCrystal.ManyPairSymbolicNode
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
variable {S T G U L F : Type} [Fintype S] [DecidableEq S] [Field L] [CharZero L] [Field F]
  [Algebra L F] {d : ℕ}

theorem manyPairSymbolicRetained (h : Fin d ≃ Q484.CrystalFull.Letter S) (lift : S × Fin 5 → T)
    (A : Q484.CrystalFull.Frame ℂ) (ha : A.det ≠ 0)
    (τ : F →+* ℂ) (g₂ : Option S × Fin 2 → L)
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (h₂ : ∀ i, τ (algebraMap L F (g₂ i)) = (E i).g₂)
    (grid : G → Fin d → ℝ) (π : Equiv.Perm G)
    (ok : G → Prop) (V : G → Values (F:=F) (fun _ : Option S × Fin 2 => Empty))
    {Ω : Set (Fin d → ℝ)} {η radius B : ℝ} (hη : 0 < η) (hr : 0 ≤ radius)
    (hb : generatorBalls ((manyPairForms h A (fun _ => A)).manyChart E) Ω η radius B)
    (hv : ∀ y, ok y → 3 * η ≤ Metric.infDist (grid (π y)) Ωᶜ →
      GridManyValues τ (V y) (manyPairForms h A (fun _ => A)) E (fun j => (grid (π y) j : ℂ)))
    (q : U → MvPolynomial (Unit × P (fun _ : Option S × Fin 2 => Empty)) L)
    (node : T → ℕ) (cut H bits J degree : ℕ) (bound : ℝ) (hb₁ : 1 ≤ bound)
    (hd : ∀ u, (q u).totalDegree ≤ degree)
    (hc : ∀ u (ψ : L →+* ℂ) j, ‖ψ ((q u).coeff j)‖ ≤ bound) :
    let labels := fun _ : Option S × Fin 2 => Empty
    let M := manyBoxBasis h A (fun s => A * Q484.Crystal.fiveShears (fun j => (node (lift (s,j)) : ℂ)))
    let chart := (manyPairForms h A (fun _ => A)).manyChart E
    (∀ p : MvPolynomial (Unit × P labels) F, p.totalDegree ≤ degree →
      (∀ (ψ : F →+* ℂ) j, ‖ψ (p.coeff j)‖ ≤ bound) →
      retainedJets Ω η cut H bits J (symbolDirections M) (conjugatePolynomial τ p chart)) →
    retainedJets Ω η cut H bits J (symbolDirections M) (conjugatePolynomial τ 1 chart) ∧
    ∀ u, ∃ p : MvPolynomial (Unit × P labels) F,
      retainedJets Ω η cut H bits J (symbolDirections M) (conjugatePolynomial τ p chart) ∧
      ∀ y, ok y → 3 * η ≤ Metric.infDist (grid (π y)) Ωᶜ → ∀ k : Fin d → ℕ, (∑ j, k j) ≤ J →
      τ (eval (fun t => (node t : F)) (manyPairSymbolicJet (denom labels) (manyPairSymbolicW h lift F g₂)
        q (point (ok y) (V y)) u k)) =
        holoMultiDeriv (symbolDirections M) k (conjugatePolynomial τ p chart)
          (fun j => (grid (π y) j : ℂ)) / ∏ j, ((k j).factorial : ℂ) := by
  intro labels M chart retained
  constructor
  · apply retained 1 (by simp)
    intro ψ j
    by_cases hj : j = 0
    · simpa [hj] using hb₁
    · simpa [coeff_one, hj, Ne.symm hj] using (zero_le_one.trans hb₁)
  intro u
  refine ⟨MvPolynomial.map (algebraMap L F) (q u),retained _ ?_ ?_,?_⟩
  · refine le_trans ?_ (hd u)
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro m hm
    apply le_totalDegree (p := q u)
    rw [mem_support_iff,coeff_map] at hm
    exact mem_support_iff.mpr (fun h => hm (by rw [h,map_zero]))
  · intro ψ j
    rw [coeff_map]
    exact hc u (ψ.comp (algebraMap L F)) j
  · intro y hy hdist k _
    exact manyPairSymbolicNode h lift A ha τ g₂ E h₂ grid π ok V hη hr hb hv q node u y hy hdist k

#print axioms manyPairSymbolicRetained
end Q484.JointCrystal
