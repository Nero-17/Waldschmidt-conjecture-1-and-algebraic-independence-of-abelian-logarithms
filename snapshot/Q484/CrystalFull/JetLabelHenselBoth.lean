import Q484.CrystalFull.JetLabelFiniteBoth
import Q484.CrystalFull.JetLabelDown
import Q484.CrystalFull.JetLabelThree
import Q484.CrystalFull.JetLabelFour

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height IsLocalRing WeierstrassCurve.Affine

set_option maxHeartbeats 2500000 in
theorem jetLabelHenselBoth
    {A R F K : Type} [CommRing A] [IsLocalRing A] [CommRing R]
    [Field F] [Field K] [DecidableEq (ResidueField A)] [DecidableEq F] [DecidableEq K]
    [HenselianRing A (maximalIdeal A)]
    (D : WeierstrassCurve (ResidueField A))
    (W : WeierstrassCurve A) (ι : A →+* F) (inj : Function.Injective ι)
    (φ : A →+* R) (i : R →+* K) (π : R →+* ResidueField A)
    (comm : ∀ a, π (φ a) = residue A a) (localUnit : ∀ z, π z ≠ 0 → IsUnit z)
    (E : WeierstrassCurve F) (V : WeierstrassCurve K) [E.IsElliptic] [V.IsElliptic]
    (source : E = W.map ι) (target : V = W.map (i.comp φ)) (special : D = W.map (residue A))
    (r₀ : E.toAffine.Point → D.toAffine.Point) (hr₀ : TracePointResidue ι (residue A) E D r₀)
    (r : V.toAffine.Point → D.toAffine.Point) (hr : TracePointResidue i π V D r)
    {N : ℕ} (unit : IsUnit (N : A))
    (cardE : Nat.card {P : E.toAffine.Point // N • P = 0} = N^2)
    (cardD : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (add₀ : JetLabelAdd N r₀) (add : JetLabelAdd N r)
    (small : (3 ∣ N ∧ IsUnit (3:A) ∧
      Nat.card {P : D.toAffine.Point // (3:ℕ) • P = 0} = 3^2) ∨
      (4 ∣ N ∧ IsUnit (4:A) ∧ Nat.card {P : D.toAffine.Point // (4:ℕ) • P = 0} = 4^2 ∧
        Nat.card {P : D.toAffine.Point // (2:ℕ) • P = 0} = 2^2))
    {n : ℕ} (dvd : n ∣ N) :
    ∃ (e₀ : killedBy n E.toAffine.Point ≃+ killedBy n D.toAffine.Point)
      (e : killedBy n V.toAffine.Point ≃+ killedBy n D.toAffine.Point),
      (∀ P, (e₀ P).val = r₀ P.val) ∧ (∀ P, (e P).val = r P.val) := by
  have aux : JetLabelFiniteAux E D r₀ N := by
    rcases small with ⟨d,u,c⟩ | ⟨d,u,c,c₂⟩
    · exact jetLabelThree W ι E D source special r₀ hr₀ d u c
    · exact jetLabelFour W ι E D source special r₀ hr₀ d u c c₂
  obtain ⟨e₀,e,h₀,h⟩ := jetLabelFiniteBoth D W ι inj φ i π comm localUnit E V source target
    special r₀ hr₀ r hr unit cardE cardD add₀ add aux
  exact ⟨jetLabelDown e₀ dvd,jetLabelDown e dvd,jetLabelDown_spec e₀ dvd h₀,
    jetLabelDown_spec e dvd h⟩

end Q484.CrystalFull
