import Q484.SingleCrystal.StreamDirectionGridLift
import Q484.JointCrystal.ManyDirectionNodePure
namespace Q484.CompareFull
open Q484.JointCrystal Q484.CrystalFull Q484.Readout Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical NumberField
variable {S I J E : Type} [Field E] [CharZero E] {d : ℕ}
    [Fintype S] [DecidableEq S] (h : Fin d ≃ Letter S)
    (lift : S × Fin 5 ↪ MarkParam I J) (r : ℕ)
    (p : MvPolynomial (Empty ⊕ Slots S) ℚ)

theorem streamDirectionCanonical (B : S → Frame E) (hb : ∀ i, (B i).det = 1)
    (anchor : S → Fin 5 → ℕ) (ha : manyAnchorValue p anchor ≠ 0)
    (rest : MarkParam I J → E) :
    ∃ z : MarkParam I J → E, (∀ i, fiveShears (fun j => z (lift (i,j))) = B i) ∧
      (∀ j, j ∉ Set.range lift → z j = rest j) ∧
      ∀ {D : ℕ} (a : ManyNode S D), manyNodeNat a = anchor →
      manyReceivingJet r B a (aeval (manyEntries Empty.elim B) p) (manyGridValueOver E p a) =
        pureCoordinates (2*r) (manyDirection S E) →
      ∀ {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L]
        (τ : K →+* L) (incl : E →+* L) (i : Fin (2*r) → Fin d),
        eval (incl ∘ z) (MvPolynomial.map τ ((streamDirectionGrid h lift r p a K).coeff i)) =
          τ (pureCoordinates (2*r) (manyDirection S K ∘ h) i) := by
  obtain ⟨u,hu,hp⟩ := manyDirectionReceivingPoint B hb
  let z := Function.extend lift u rest
  have hzu : z ∘ lift = u := by
    funext j
    exact lift.injective.extend_apply u rest j
  refine ⟨z,?_,?_,?_⟩
  · intro i
    have hzi : (fun j => z (lift (i,j))) = fun j => u (i,j) := funext fun j => congrFun hzu (i,j)
    rw [hzi,hu]
  · intro j hj
    simp [z,Function.extend,show ¬ ∃ t, lift t = j from hj]
  · intro D a hy he K L _ _ _ _ τ incl i
    have hz := (manyReceivingJet_pure_iff r p a B hb anchor ha hy).mp he
    refine streamDirectionGrid_true h lift r p a τ (incl ∘ z) ?_ i
    have hτ : τ.comp (algebraMap ℚ K) = incl.comp (algebraMap ℚ E) := by
      ext x
      simp
    rw [Function.comp_assoc,hzu,hτ]
    have heval (q : MvPolynomial (S × Fin 5) ℚ) :
        eval₂Hom (incl.comp (algebraMap ℚ E)) (incl ∘ u) q = incl (aeval u q) := by
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add q t hq ht => simp only [map_add,hq,ht]
      | mul_X q j hq => simp only [map_mul,hq,eval₂Hom_X',aeval_X,Function.comp_apply]
    rw [heval,hp,hz,map_zero]

#print axioms streamDirectionCanonical
end Q484.CompareFull
