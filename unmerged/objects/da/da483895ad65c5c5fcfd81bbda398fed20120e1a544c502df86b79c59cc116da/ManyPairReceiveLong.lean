import Q484.JointCrystal.ManyPairReceiveTransport
import Q484.CrystalFull.JetManyFramesForty
namespace Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.CrystalFull Q484.Crystal MvPolynomial Matrix
noncomputable section
set_option maxHeartbeats 2400000
variable {S L F K V U : Type} [Fintype S] [DecidableEq S] [Field L] [CharZero L]
  [Field F] [Algebra L F] [NormedField K] [CharZero K] {d : ℕ}
local notation "Lab" => (fun _ : Option S × Fin 2 => Empty)
local notation "Axis" => ((Option S × Fin 2) × Fin 3)

variable (h : Fin d ≃ Letter S)
theorem manyPairReceiveLong (lift : S × Fin 5 → V) (σ : F →+* K)
    (B : S → Q484.CrystalFull.Frame K) (z : V → K)
    (hz : ∀ i, fiveShears (fun j => z (lift (i,j))) = B i)
    (A D : Option S → Polynomial L) (f : U → MvPolynomial Axis L) (t : L) (H : ℕ)
    {R : Type} [CommRing R] (i : R →+* K)
    (a₁ a₃ b₂ : Option S → PowerSeries R) (x y b : Option S × Fin 2 → PowerSeries R)
    {ok : Prop} (a : Values (F:=F) Lab) (ho : ok) (ha : a.X = 0)
    (hx : ∀ j, σ (a.W j) = i (PowerSeries.constantCoeff (x j)) +
      i (PowerSeries.constantCoeff (b₂ j.1))/12)
    (hy : ∀ j, σ (a.W' j) = 2*i (PowerSeries.constantCoeff (y j)) +
      i (PowerSeries.constantCoeff (a₁ j.1))*i (PowerSeries.constantCoeff (x j)) +
      i (PowerSeries.constantCoeff (a₃ j.1)))
    (hb : ∀ j, σ (a.B j) = i (PowerSeries.constantCoeff (b j)) +
      i (PowerSeries.constantCoeff (a₁ j.1))/2)
    (u : U) (k : Fin d → ℕ) :
    let Q := fun v => jetManyTransport Prod.fst A D (f v) t H
    let φ := σ.comp (algebraMap L F)
    eval z (MvPolynomial.map σ (manyPairSymbolicJet (denom Lab)
      (manyPairSymbolicW h lift F (fun i => (A i.1).eval 0))
      (fun v => rename (manyPairJetRename S) (Q v)) (point ok a) u k)) =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
        (aeval (jetPointFamily (jetManyLongAt Prod.fst (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b)
          (fun j => φ ((A j.1).eval 0) / 2)
          (fun j l => (j.1.elim (1 : Q484.CrystalFull.Frame K) B) *ᵥ manyPairUnitAxis h j l))
            (MvPolynomial.map φ (Q u))) := by
  intro Q φ
  have he : (fun j : Axis => ![σ (a.W j.1),σ (a.W' j.1),σ (a.B j.1)] j.2) =
      jetManyLongAt Prod.fst (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b := by
    funext j
    simp only [jetManyLongAt,jetLongAt,hx,hy,hb,RingHom.comp_apply]
  rw [← he]
  exact manyPairReceiveTransport h lift σ B z hz A D f t H a ho ha u k

#print axioms manyPairReceiveLong
end
end Q484.JointCrystal
