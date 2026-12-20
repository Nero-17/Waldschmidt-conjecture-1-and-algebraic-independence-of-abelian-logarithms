import Q484.SignedFull.DirectPsiRawMatch
import Q484.SignedFull.DirectPsiRawFlowActual
import Q484.HeightFull.ChosenManyPsiReindex
import Q484.HeightFull.ChosenManyPsiRename
namespace Q484.Signed.Direct
open Q484.Height Q484.Crystal Q484.Mixed Q484.Smooth Q484.Readout Q484.Local MvPolynomial Q484.Height.MarkedProjection Q484.HeightGrid NumberField
open scoped Classical NumberField
set_option maxHeartbeats 2400000

theorem psiRawLetterRename {V W F : Type} [Field F] {d : ℕ} (e : V → W)
    (p : MvPolynomial V F) (a : W → (Fin d → ℕ) → F) :
    letterCoeff (rename e p) a = letterCoeff p (a ∘ e) := by
  let g : W → MvPowerSeries (Fin d) F :=
    fun i => fun m => a i (Finsupp.equivFunOnFinite m)
  have hg (i k) : RingHom.id F (a i k) =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k) (g i) := by
    change a i k = a i (Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm k))
    rw [Equiv.apply_symm_apply]
  funext k
  refine (directPsiRawMatch (RingHom.id F) (rename e p) a g hg k).trans
    (Eq.trans ?_ (directPsiRawMatch (RingHom.id F) p (a ∘ e) (g ∘ e) (fun i => hg (e i)) k).symm)
  have he : (eval₂Hom (MvPowerSeries.C.comp (RingHom.id F)) g).comp (rename e).toRingHom =
      eval₂Hom (MvPowerSeries.C.comp (RingHom.id F)) (g ∘ e) := by
    ext <;> simp
  exact congrArg (MvPowerSeries.coeff _) (DFunLike.congr_fun he p)

theorem psiRawDataReindex {I F S : Type} [Field F] [NumberField F] {d N J : ℕ}
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] [NeZero N] [Fintype S]
    {L : I ⊕ (Bool × Fin 2) → Type}
    (p : S → MvPolynomial (Unit × P L) F)
    (a : (Fin d → ZMod N) → Unit × P (L ∘ (psiAxisEquiv I).symm) → (Fin d → ℕ) → F)
    {R H : ℝ} {c : ℕ}
    (data : jetRowCosts q place J (fun u y k (_ : Unit) =>
      letterCoeff (rename (psiPReindex L) (p u)) (a y) k) R c H H H) :
    jetRowCosts q place J (fun u y k (_ : Unit) =>
      letterCoeff (p u) (a y ∘ psiPReindex L) k) R c H H H := by
  simpa only [psiRawLetterRename] using data

#print axioms psiRawDataReindex
end Q484.Signed.Direct
