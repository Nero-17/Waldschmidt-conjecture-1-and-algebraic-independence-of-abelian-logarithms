import Q484.JointCrystal.ManyPairScaledMask
namespace Q484.JointCrystal
open Q484.Scales Q484.SingleCrystal Filter
open Q484.Height.MarkedProjection Q484.CrystalFull Q484.Crystal MvPolynomial Matrix
noncomputable section
set_option maxHeartbeats 4300000
variable {S L K : Type} [Fintype S] [DecidableEq S] [Field L] [CharZero L]
  [NormedField K] [CharZero K] {d : ℕ}
local notation "Lab" => (fun _ : Option S × Fin 2 => Empty)
local notation "Axis" => ((Option S × Fin 2) × Fin 3)



open Q484.HeightFull Q484.Smooth
local notation "Vars" => (Unit × P Lab)
variable {R : Type} [CommRing R]
set_option backward.isDefEq.respectTransparency true
def manyPairAxisGeometry (_h : Fin d ≃ Letter S) (φ : L →+* K) (A D : Option S → Polynomial L)
    (hn : ∀ s, (A s^3-27*D s^2).eval 0 ≠ 0) (i : R →+* K)
    {F : Type} [Field F] (σ : F →+* K) (e : PowerSeries R →+* K) (a a₁v : Values (F:=F) Lab) : Prop :=
    let r := fun s => jetStandardBase (σ := Fin d) φ (A s) (D s) (hn s)
      ∃ (Ω G : Option S × Fin 2 → Type) (_ : ∀ j, Field (Ω j)) (_ : ∀ j, CharZero (Ω j))
        (_ : ∀ j, Algebra K (Ω j)) (_ : ∀ j, AddCommGroup (G j))
        (a₁ a₃ b₂ : Option S → PowerSeries R) (x y b : Option S × Fin 2 → PowerSeries R),
      (a.X = 0) ∧
    (∀ j, σ (a.W j) = i (PowerSeries.constantCoeff (x j)) +
      i (PowerSeries.constantCoeff (b₂ j.1))/12) ∧
    (∀ j, σ (a.W' j) = 2*i (PowerSeries.constantCoeff (y j)) +
      i (PowerSeries.constantCoeff (a₁ j.1))*i (PowerSeries.constantCoeff (x j)) +
      i (PowerSeries.constantCoeff (a₃ j.1))) ∧
    (∀ j, σ (a.B j) = i (PowerSeries.constantCoeff (b j)) +
      i (PowerSeries.constantCoeff (a₁ j.1))/2) ∧
      (a₁v.X = 0) ∧
    (∀ j, σ (a₁v.W j) = e (x j) + e (b₂ j.1)/12) ∧
    (∀ j, σ (a₁v.W' j) = 2*e (y j) + e (a₁ j.1)*e (x j) + e (a₃ j.1)) ∧
    (∀ j, σ (a₁v.B j) = e (b j) + e (a₁ j.1)/2) ∧
    ( ∀ j : Option S × Fin 2, let z := jetLongNumerator (a₁ j.1) (a₃ j.1) (b₂ j.1) (x j) (y j) (b j); Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r j.1).c (r j.1).B (r j.1).α (r j.1).β))
end
end Q484.JointCrystal
