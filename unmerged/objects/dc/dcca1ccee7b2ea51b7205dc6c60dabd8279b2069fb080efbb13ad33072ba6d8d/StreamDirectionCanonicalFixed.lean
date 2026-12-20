import Q484.SingleCrystal.StreamDirectionGridFixed
import Q484.SingleCrystal.StreamDirectionCanonical
namespace Q484.CompareFull
open Q484.JointCrystal Q484.CrystalFull Q484.Readout Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical NumberField
variable {S I J E : Type} [Field E] [CharZero E] {d : ℕ}
    [Fintype S] [DecidableEq S] (h : Fin d ≃ Letter S)
    (lift : S × Fin 5 ↪ MarkParam I J) (r : ℕ)
    (p : MvPolynomial (Empty ⊕ Slots S) ℚ)
theorem streamDirectionCanonicalFixed (B : S → Frame E) (hb : ∀ i, (B i).det = 1)
    (anchor : S → Fin 5 → ℕ) (ha : manyAnchorValue p anchor ≠ 0)
    (rest : MarkParam I J → E) :
    ∃ (bound den deg : ℕ) (mass : ℝ) (z : MarkParam I J → E),
      0 < den ∧ (∀ i j, anchor i j ≤ bound) ∧
      (∀ i, fiveShears (fun j => z (lift (i,j))) = B i) ∧
      (∀ j, j ∉ Set.range lift → z j = rest j) ∧
      ∀ {D : ℕ} (a : ManyNode S D), manyNodeNat a = anchor →
      (manyReceivingJet r B a (aeval (manyEntries Empty.elim B) p) (manyGridValueOver E p a) =
        pureCoordinates (2*r) (manyDirection S E) ↔ aeval (manyEntries Empty.elim B) p = 0) ∧
      ∀ (K : Type) [Field K] [NumberField K],
        manyGridValueOver K p a ≠ 0 ∧
        (streamDirectionGrid h lift r p a K).denominator = den ∧
        (streamDirectionGrid h lift r p a K).degree = deg ∧
        (streamDirectionGrid h lift r p a K).mass = mass ∧
        (manyReceivingJet r B a (aeval (manyEntries Empty.elim B) p) (manyGridValueOver E p a) =
          pureCoordinates (2*r) (manyDirection S E) →
          ∀ {L : Type} [Field L] [CharZero L] (τ : K →+* L) (incl : E →+* L)
            (i : Fin (2*r) → Fin d),
            eval (incl ∘ z) (MvPolynomial.map τ ((streamDirectionGrid h lift r p a K).coeff i)) =
              τ (pureCoordinates (2*r) (manyDirection S K ∘ h) i)) := by
  obtain ⟨bound,den,deg,mass,hd,hs,params⟩ := streamDirectionGrid_fixed h lift r p anchor ha
  obtain ⟨z,hz,hr,recv⟩ := streamDirectionCanonical h lift r p B hb anchor ha rest
  refine ⟨bound,den,deg,mass,z,hd,hs,hz,hr,?_⟩
  intro D a hy
  refine ⟨manyReceivingJet_pure_iff r p a B hb anchor ha hy,?_⟩
  intro K _ _
  obtain ⟨hn,hden,hdeg,hmass⟩ := params a hy K
  refine ⟨hn,hden,hdeg,hmass,?_⟩
  intro he L _ _ τ incl i
  exact recv a hy he τ incl i

#print axioms streamDirectionCanonicalFixed
end Q484.CompareFull
