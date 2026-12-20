import Q484.JointCrystal.ManyPairMovingGeometry
import Q484.JointCrystal.ManyPairMovingMark
namespace Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.CrystalFull Q484.Crystal Q484.Smooth Q484.Height IsLocalRing
noncomputable section
variable {S F L K : Type} [Field L] [CharZero L] [Field F] [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] [IsAlgClosed K] {d : ℕ}
local notation "Lab" => (fun _ : Option S × Fin 2 => Empty)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
open scoped Classical in
theorem manyPairMovingAll (φ : L →+* K) (R : Subring K) [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] (ℓ : ℕ) [CharP (ResidueField (PowerSeries R)) ℓ]
    (mem : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1)
    (hp : ℓ.Prime) (c d₀ : Option S → Fin 5 → R) (C D₀ : Option S → Fin 5 → L)
    (eqC : ∀ s, φ ∘ C s = R.subtype ∘ c s) (eqD : ∀ s, φ ∘ D₀ s = R.subtype ∘ d₀ s)
    [∀ s, ((jetModelFive (c s) (d₀ s)).map (Polynomial.evalRingHom 0)).IsElliptic]
    (count : ∀ s, ∀ n : ℕ, ¬ ℓ ∣ n → Nat.card {T :
      ((jetModelFive (C s) (D₀ s)).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))).toAffine.Point //
        n • T = 0} = n^2)
    (u : L) (hu : ‖φ u‖ < 1) (e : PowerSeries R →+* K) (ex : e PowerSeries.X = φ u)
    (es : ∀ s : PowerSeries R, HasSum (fun n : ℕ => R.subtype (PowerSeries.coeff n s) * (φ u)^n) (e s))
    (n : ℕ) (hn : 0 < n) (prime : ¬ ℓ ∣ n) :
    let J₀ := fun s => jetModelFive (c s) (d₀ s)
    let J := fun s => jetModelFive (C s) (D₀ s)
    let A := fun s => (J s).c₄ * Polynomial.C (12:L)⁻¹
    let D := fun s => (J s).c₆ * Polynomial.C (216:L)⁻¹
    let E₀ := fun s => (J s).map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))
    let E₁ := fun s => (J s).map ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ))
    let W := fun s => ((J₀ s).map (Polynomial.aeval (PowerSeries.X : PowerSeries R) : Polynomial R →ₐ[R] PowerSeries R).toRingHom).map (residue (PowerSeries R))
    ∀ h : ∀ s, (A s^3-27*D s^2).eval 0 ≠ 0,
    let r := fun s => jetStandardBase (σ := Fin d) φ (A s) (D s) (h s)
    ∃ (v₀ : ∀ s, killedBy n (E₀ s).toAffine.Point ≃+ killedBy n (W s).toAffine.Point)
      (v₁ : ∀ s, killedBy n (E₁ s).toAffine.Point ≃+ killedBy n (W s).toAffine.Point)
      (B₀ B₁ : ∀ s, (W s).toAffine.Point → K),
    (∀ s, JetModelSlopeLaw (W s) (E₀ s) (v₀ s) (B₀ s)) ∧
    (∀ s, JetModelSlopeLaw (W s) (E₁ s) (v₁ s) (B₁ s)) ∧
    ∀ (σ : F →+* K) (a a₁v : Values (F:=F) Lab) (_ : a.X = 0) (_ : a₁v.X = 0)
      (T : ∀ j : Option S × Fin 2, (W j.1).toAffine.Point)
      (_ : ∀ j, n • T j = 0) (_ : ∀ j, T j ≠ 0),
    (∀ j : Option S × Fin 2, let P := jetLabelPoint (v₀ j.1) (T j)
                           let Q := jetLabelPoint (v₁ j.1) (T j)
                           σ (a.W j) = affineCoords (E₀ j.1).toAffine P false + (E₀ j.1).b₂/12 ∧
                           σ (a.W' j) = 2*affineCoords (E₀ j.1).toAffine P true + (E₀ j.1).a₁ * affineCoords (E₀ j.1).toAffine P false + (E₀ j.1).a₃ ∧
                           σ (a.B j) = B₀ j.1 (T j) ∧
                           σ (a₁v.W j) = affineCoords (E₁ j.1).toAffine Q false + (E₁ j.1).b₂/12 ∧
                           σ (a₁v.W' j) = 2*affineCoords (E₁ j.1).toAffine Q true + (E₁ j.1).a₁ * affineCoords (E₁ j.1).toAffine Q false + (E₁ j.1).a₃ ∧
                           σ (a₁v.B j) = B₁ j.1 (T j)) →
      ∃ (Ω G : Option S × Fin 2 → Type) (_ : ∀ j, Field (Ω j)) (_ : ∀ j, CharZero (Ω j))
        (_ : ∀ j, Algebra K (Ω j)) (_ : ∀ j, AddCommGroup (G j))
        (a₁ a₃ b₂ : Option S → PowerSeries R) (x y b : Option S × Fin 2 → PowerSeries R),
      (a.X = 0) ∧
    (∀ j, σ (a.W j) = R.subtype (PowerSeries.constantCoeff (x j)) +
      R.subtype (PowerSeries.constantCoeff (b₂ j.1))/12) ∧
    (∀ j, σ (a.W' j) = 2*R.subtype (PowerSeries.constantCoeff (y j)) +
      R.subtype (PowerSeries.constantCoeff (a₁ j.1))*R.subtype (PowerSeries.constantCoeff (x j)) +
      R.subtype (PowerSeries.constantCoeff (a₃ j.1))) ∧
    (∀ j, σ (a.B j) = R.subtype (PowerSeries.constantCoeff (b j)) +
      R.subtype (PowerSeries.constantCoeff (a₁ j.1))/2) ∧
      (a₁v.X = 0) ∧
    (∀ j, σ (a₁v.W j) = e (x j) + e (b₂ j.1)/12) ∧
    (∀ j, σ (a₁v.W' j) = 2*e (y j) + e (a₁ j.1)*e (x j) + e (a₃ j.1)) ∧
    (∀ j, σ (a₁v.B j) = e (b j) + e (a₁ j.1)/2) ∧
    ( ∀ j : Option S × Fin 2, let z := jetLongNumerator (a₁ j.1) (a₃ j.1) (b₂ j.1) (x j) (y j) (b j); Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries R.subtype (z 0))
      (jetLongSeries R.subtype (z 1)) (jetLongSeries R.subtype (z 2)) (r j.1).c (r j.1).B (r j.1).α (r j.1).β)) := by
  intro J₀ J A D E₀ E₁ W h r
  have per := fun s => manyPairMovingMark (σ:=Fin d) φ R ℓ mem hp (c s) (d₀ s) (C s) (D₀ s)
    (eqC s) (eqD s) (count s) u hu e ex es n hn prime (h s)
  choose m v₀ v₁ B₀ B₁ hv using per
  refine ⟨v₀,v₁,B₀,B₁,fun s => (hv s).1,fun s => (hv s).2.1,?_⟩
  intro σ a a₁v hx hx₁ T ht nt coords
  let Ω := FractionRing (PowerSeries K)
  letI := jetModelFrac_charZero K
  refine manyPairMovingGeometry (d:=d) φ A D h R.subtype e σ a a₁v hx hx₁
    (fun _ => Ω) (fun j => killedBy (n*m j.1) (W j.1).toAffine.Point)
    (fun s => Polynomial.aeval (PowerSeries.X : PowerSeries R) (J₀ s).a₁)
    (fun s => Polynomial.aeval (PowerSeries.X : PowerSeries R) (J₀ s).a₃)
    (fun s => Polynomial.aeval (PowerSeries.X : PowerSeries R) (J₀ s).b₂) ?_
  intro j
  refine ((hv j.1).2.2 (T j) (ht j) (nt j)).elim fun x h₁ => h₁.elim fun y h₂ => h₂.elim fun b H => ?_
  have hc := coords j
  exact ⟨x,y,b,H.1,hc.1.trans H.2.1,hc.2.1.trans H.2.2.1,hc.2.2.1.trans H.2.2.2.1,
    hc.2.2.2.1.trans H.2.2.2.2.1,hc.2.2.2.2.1.trans H.2.2.2.2.2.1,hc.2.2.2.2.2.trans H.2.2.2.2.2.2⟩
#print axioms manyPairMovingAll
end
end Q484.JointCrystal
