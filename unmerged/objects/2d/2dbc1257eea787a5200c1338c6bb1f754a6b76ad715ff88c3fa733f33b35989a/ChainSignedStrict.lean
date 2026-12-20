import Q484.Signed.SelmerContinuousInputs
namespace Q484.Signed
open scoped PowerSeries.WithPiTopology
set_option Elab.async false
set_option maxHeartbeats 1800000

theorem continuousDualAction.restrict {p : ℕ} [Fact p.Prime] {T : Type*} [AddCommGroup T]
    {B S : AddSubgroup T} [Module (PowerSeries ℤ_[p]) (KummerChar B)] {e : T ≃+ T}
    (hb : continuousDualAction p B e) (le : S ≤ B) (stable : ∀ x, x ∈ S ↔ e x ∈ S) :
    ∃ _ : Module (PowerSeries ℤ_[p]) (KummerChar S), continuousDualAction p S e := by
  let i := AddSubgroup.inclusion le
  let f := kummerPull i
  have sur : Function.Surjective f :=
    CharacterModule.dual_surjective_of_injective i.toIntLinearMap
      (fun _ _ h => Subtype.ext (congrArg (fun w : B => w.val) h))
  have hx (a b : KummerChar B) (he : f a = f b) :
      f ((PowerSeries.X : PowerSeries ℤ_[p]) • a) = f ((PowerSeries.X : PowerSeries ℤ_[p]) • b) := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := (cyclotomicStableEquiv e S stable).surjective x
    let z := cyclotomicStableEquiv e S stable y
    have eq (w : S) : a (i w) = b (i w) := DFunLike.congr_fun he w
    have h := hb.2 a (i y) (i z) rfl
    rw [eq z,eq y] at h
    exact add_right_cancel (h.trans (hb.2 b (i y) (i z) rfl).symm)
  have compat (a b : KummerChar B) (he : f a = f b) (r : PowerSeries ℤ_[p]) :
      f (r • a) = f (r • b) := by
    have hc (z : ℤ_[p]) : f (PowerSeries.C z • a) = f (PowerSeries.C z • b) := by
      apply AddMonoidHom.ext
      intro x
      have hC : Continuous (PowerSeries.C (R := ℤ_[p])) := PowerSeries.WithPiTopology.continuous_C
      refine DenseRange.induction_on PadicInt.denseRange_natCast z ?_ ?_
      · exact isClosed_eq ((hb.1 a (i x)).comp hC) ((hb.1 b (i x)).comp hC)
      · intro n
        simp only [map_natCast,Nat.cast_smul_eq_nsmul,map_nsmul,he]
    have hq (q : Polynomial ℤ_[p]) :
        f ((q : PowerSeries ℤ_[p]) • a) = f ((q : PowerSeries ℤ_[p]) • b) := by
      induction q using Polynomial.induction_on with
      | C z => simpa only [Polynomial.coe_C] using hc z
      | add q t hq ht => rw [Polynomial.coe_add,add_smul,add_smul,map_add,map_add,hq,ht]
      | monomial n z ih =>
        rw [pow_succ',← mul_assoc,mul_comm (Polynomial.C z),mul_assoc,
          Polynomial.coe_mul,Polynomial.coe_X,mul_smul,mul_smul]
        exact hx _ _ ih
    apply AddMonoidHom.ext
    intro x
    refine DenseRange.induction_on (PowerSeries.WithPiTopology.denseRange_toPowerSeries ℤ_[p]) r ?_ ?_
    · exact isClosed_eq (hb.1 a (i x)) (hb.1 b (i x))
    · exact fun q => DFunLike.congr_fun (hq q) x
  have sur2 := sur
  choose g hg using sur2
  letI : SMul (PowerSeries ℤ_[p]) (KummerChar S) := ⟨fun r x => f (r • g x)⟩
  have hf (r : PowerSeries ℤ_[p]) (a : KummerChar B) : f (r • a) = r • f a :=
    compat _ _ (hg (f a)).symm r
  letI : Module (PowerSeries ℤ_[p]) (KummerChar S) :=
    Function.Surjective.module (PowerSeries ℤ_[p]) f sur hf
  refine ⟨inferInstance,?_,?_⟩
  · intro a x
    obtain ⟨b,rfl⟩ := sur a
    simp_rw [← hf]
    exact hb.1 b (i x)
  · intro a x y h
    obtain ⟨b,rfl⟩ := sur a
    rw [← hf]
    exact hb.2 b (i x) (i y) h

#print axioms continuousDualAction.restrict
end Q484.Signed
