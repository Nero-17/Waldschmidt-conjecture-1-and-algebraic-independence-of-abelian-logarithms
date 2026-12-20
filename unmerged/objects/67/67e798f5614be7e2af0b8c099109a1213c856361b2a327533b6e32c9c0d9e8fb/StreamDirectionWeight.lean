import Q484.SingleCrystal.StreamDirectionGrowth
namespace Q484.CompareFull
open Q484.Signed Q484.Criterion Q484.Readout Q484.JointCrystal Q484.CrystalFull Q484.Crystal Q484.HeightGrid Q484.Height MvPolynomial Filter
open scoped Classical
variable {S : Type} [Fintype S] [DecidableEq S] {d : ℕ}
    (h : Fin d ≃ Letter S) (r : ℕ) (p : MvPolynomial (Empty ⊕ Slots S) ℚ)
theorem streamDirectionWeight (anchor : S → Fin 5 → ℕ) (b : ℕ) :
    ∃ e : ℕ, ∀ᶠ m : ℕ in atTop, ∀ {I J K : Type} [Field K] [NumberField K] {D L : ℕ}
      (lift : S × Fin 5 ↪ MarkParam I J) (a : ManyNode S D), manyNodeNat a = anchor →
      ∀ (hL : L ≤ D+1) (x : MarkParam I J → Fin L) (ψ : K →+* ℂ), L ≤ m^b →
      ∀ i, ‖ψ (eval (fun j => gridNode K (x j)) ((streamDirectionGrid h lift r p a K).coeff i))‖ ≤ (m:ℝ)^e := by
  let n := Finset.univ.sup fun i => Finset.univ.sup (anchor i)
  obtain ⟨a₀,ha₀⟩ := manyNode_exists (D:=n) anchor (by
    intro i j
    exact (Finset.le_sup (f:=anchor i) (Finset.mem_univ j)).trans
      (Finset.le_sup (f:=fun i => Finset.univ.sup (anchor i)) (Finset.mem_univ i)))
  obtain ⟨e,he⟩ := streamDirectionGrowthAll (manyDirectionNodeCompose h r p a₀ ℚ) b
  refine ⟨e,?_⟩
  filter_upwards [he] with m hm
  intro I J K _ _ D L lift a ha hL x ψ hl i
  let y := streamDirectionSmallNode lift hL x
  have hx (j : S × Fin 5) : ‖algebraMap ℚ ℂ (manyNaturalPoint y j)‖ ≤ (m:ℝ)^b := by
    simp only [manyNaturalPoint,map_natCast,Complex.norm_natCast]
    exact_mod_cast (show (y j.1 j.2).val ≤ m^b from (x (lift (j.1,j.2))).isLt.le.trans hl)
  have heq : manyDirectionNodeCompose h r p a₀ ℚ = manyDirectionNodeCompose h r p a ℚ := by
    unfold manyDirectionNodeCompose
    rw [manyNodeDirection_anchor p a₀ a (ha₀.trans ha.symm)]
  have hw := hm (manyNaturalPoint y) hx i
  rw [heq] at hw
  have eq := congrFun (streamDirectionGrid_small h lift r p a hL x ψ) i
  have eq' := congrFun (manyDirectionNodeCompose_eval h r p a y (algebraMap ℚ ℂ)) i
  have hxy : (fun t => algebraMap ℚ ℚ (manyNaturalPoint y t)) = manyNaturalPoint y := by
    funext t
    simp
  try dsimp only at eq
  try dsimp only at eq'
  rw [hxy] at eq'
  exact (congrArg norm (eq.trans eq'.symm)).trans_le hw

#print axioms streamDirectionWeight
end Q484.CompareFull


