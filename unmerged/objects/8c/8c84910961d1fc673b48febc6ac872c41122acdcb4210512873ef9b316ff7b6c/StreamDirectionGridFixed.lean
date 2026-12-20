import Q484.SingleCrystal.StreamDirectionGridAnchor
namespace Q484.CompareFull
open Q484.JointCrystal Q484.CrystalFull Q484.Readout Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical NumberField
variable {K S I J : Type} [Field K] [NumberField K] {d D M : ℕ}
    [Fintype S] [DecidableEq S] (h : Fin d ≃ Letter S)
    (lift : S × Fin 5 → MarkParam I J) (r : ℕ)
    (p : MvPolynomial (Empty ⊕ Slots S) ℚ) (a : ManyNode S D) (b : ManyNode S M)

theorem streamDirectionGrid_fixed (anchor : S → Fin 5 → ℕ) (ha : manyAnchorValue p anchor ≠ 0) :
    ∃ (bound den deg : ℕ) (mass : ℝ), 0 < den ∧
      (∀ i j, anchor i j ≤ bound) ∧
      ∀ {D : ℕ} (a : ManyNode S D), manyNodeNat a = anchor →
      ∀ (F : Type) [Field F] [NumberField F],
        manyGridValueOver F p a ≠ 0 ∧
        (streamDirectionGrid h lift r p a F).denominator = den ∧
        (streamDirectionGrid h lift r p a F).degree = deg ∧
        (streamDirectionGrid h lift r p a F).mass = mass := by
  let n := Finset.univ.sup fun i => Finset.univ.sup (anchor i)
  have hn : ∀ i j, anchor i j ≤ n := by
    intro i j
    exact (Finset.le_sup (f:=anchor i) (Finset.mem_univ j)).trans
      (Finset.le_sup (f:=fun i => Finset.univ.sup (anchor i)) (Finset.mem_univ i))
  obtain ⟨b,hb⟩ := manyNode_exists anchor hn
  let w := streamDirectionGrid h lift r p b ℚ
  refine ⟨n,w.denominator,w.degree,w.mass,w.pos,hn,?_⟩
  intro D a hy F _ _
  refine ⟨?_, streamDirectionGrid_uniform (K:=F) h lift r p a b ℚ (hy.trans hb.symm)⟩
  rw [manyGridValueOver_ne_zero_iff,manyGridValue_anchor,hy]
  exact ha

#print axioms streamDirectionGrid_fixed
end Q484.CompareFull
