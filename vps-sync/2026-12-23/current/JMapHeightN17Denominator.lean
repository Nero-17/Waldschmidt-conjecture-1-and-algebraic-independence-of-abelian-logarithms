import Q484.HeightGrid.MarkProductIntegral
namespace Q484.HeightGrid
open NumberField MvPolynomial Q484.Height Q484.Crystal
open scoped NumberField

theorem n17_denominator {F I J T ι : Type} [Field F] [NumberField F]
    (S : ι → MarkSeries I J F T) (x : I → F)
    (P : ι → MvPolynomial (MarkParam I J) F)
    (b base N c cut degree jet : ℕ) (hb : 0 < b) (hbase : 0 < base) (hN : 0 < N)
    (orig : ∀ i, clearsGrid b (P i))
    (terms : ∀ i, (S i).integralTerms x base N c cut degree jet) :
    let d := b * jetDenominator base N c cut degree jet
    0 < d ∧ ∀ i,
      clearsGrid d (P i * jetCut ((S i).layer x) cut) ∧
      ∀ L : ℕ, ∀ u : MarkParam I J → Fin L, ∃ y : 𝓞 F,
        ∀ (K : Type) [Field K] (σ : F →+* K),
          (d : K) * σ (eval (fun j => Q484.Criterion.gridNode F (u j))
            (P i * jetCut ((S i).layer x) cut)) = σ (algebraMap (𝓞 F) F y) := by
  intro d
  refine ⟨Nat.mul_pos hb (jetDenominator_pos hbase hN c cut degree jet),?_⟩
  intro i
  have clear := (orig i).mul (terms i).clear
  refine ⟨clear,?_⟩
  intro L u
  obtain ⟨y,hy⟩ := clear.eval_node u
  refine ⟨y,?_⟩
  intro K inst σ
  simpa only [map_mul,map_natCast] using congrArg σ hy
#print axioms n17_denominator
end Q484.HeightGrid
