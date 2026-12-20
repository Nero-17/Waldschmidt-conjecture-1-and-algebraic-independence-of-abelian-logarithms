import Q484.HeightFull.Rank61SinglePsiEnvelope
import Q484.MixedFull.ProductJetEnvelope
import Q484.HeightFull.Rank61SingleLabelBound
namespace Q484.HeightGrid
open Q484.Mixed Q484.Readout Q484.Height Q484.Crystal MvPolynomial NumberField IsDedekindDomain Q484.Local Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 3000000

open Q484.Smooth Q484.Arch
theorem rank61SinglePsiMatrix {I J A T F S Base : Type} [Field F] [NumberField F] [Fintype A]
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Fintype S] {N : ℕ} [NeZero N]
    [Field Base] [NumberField Base] [Algebra Base F]
    {d D : ℕ} (f : Fin D ≃ Col I J) (e : Fin d ≃ SingleCol I J)
    (row col : J → I) (W : Col I J → A → MvPolynomial A F)
    (point : (Fin D → ZMod N) → A → F) (terms : S → ℕ → Finset T) (q : S → ℕ → T → MvPolynomial A F)
    (index : S → ∀ h, T → Fin h → MarkParam I J) (c : I → F) (cut order : ℕ)
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] [Nonempty ↥(primesOverFinset place (𝓞 F))] (R cost recv arch : ℝ) :
    let entry := fun u (y : Fin D → ZMod N) l m => (jetCut
      ((chosenPsiSeries f row col W (point y) (terms u) (q u) (index u) l).layer c) cut).coeff m
    jetRowCosts p place order entry R 0 cost recv arch →
    let left := fun u => productJet order (fun y : Multiplicative (Fin d → ZMod N) =>
      rank61SingleSymbolic f e row col W (point (y.toAdd ∘ e.symm ∘ collapseCol ∘ f))
        (chosenPsiCut (terms u) (q u) (index u) c cut))
    jointEnvelope (K:=F) (fun z => ∃ u i j m, (left u i j).coeff m = z)
      (cost + Real.log (((order+1)^D : ℕ) : ℝ)) := by
  intro entry h left
  have env := rank61SinglePsiEnvelope f e row col W point terms q index c cut order p place R cost recv arch h
  apply jointWithZero env
  rintro _ ⟨u,i,j,m,rfl⟩
  simp only [left, productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
  have entryCase {P : Prop} [Decidable P] {a : MvPolynomial (MarkParam I J) F}
      {T : F → Prop} (ha : T (a.coeff m)) :
      (if P then a else 0).coeff m = 0 ∨ T ((if P then a else 0).coeff m) := by
    by_cases hp : P
    · right
      simpa only [hp,↓reduceIte] using ha
    · left
      simp [hp]
  apply entryCase (T:=fun z => ∃ u y k, (∑ j, k j) ≤ order ∧ ∃ m,
    (rank61SingleSymbolic f e row col W (point y)
      (chosenPsiCut (terms u) (q u) (index u) c cut) k).coeff m = z)
  refine ⟨u,j.2.toAdd ∘ e.symm ∘ collapseCol ∘ f,i.1.val - j.1.val,?_,m,rfl⟩
  refine (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (j.1.val t))).trans ?_
  exact (Nat.le_succ _).trans i.1.property

#print axioms rank61SinglePsiMatrix
end Q484.HeightGrid