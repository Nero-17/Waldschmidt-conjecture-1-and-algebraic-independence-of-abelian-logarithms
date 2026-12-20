import Q484.JointCrystal.ManyPairScaledMask
namespace Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.CrystalFull Q484.Crystal Q484.Smooth
noncomputable section
variable {S F L K R : Type} [Field L] [CharZero L] [Field F] [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] [CommRing R] {d : ℕ}
local notation "Lab" => (fun _ : Option S × Fin 2 => Empty)
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true
theorem manyPairMovingGeometry (φ : L →+* K) (A D : Option S → Polynomial L)
    (hn : ∀ s, (A s^3-27*D s^2).eval 0 ≠ 0) (i : R →+* K) (e : PowerSeries R →+* K)
    (σ : F →+* K) (a a₁v : Values (F:=F) Lab) (hx : a.X = 0) (hx₁ : a₁v.X = 0)
    (Ω G : Option S × Fin 2 → Type) [∀ j, Field (Ω j)] [∀ j, CharZero (Ω j)]
    [∀ j, Algebra K (Ω j)] [∀ j, AddCommGroup (G j)]
    (a₁ a₃ b₂ : Option S → PowerSeries R) :
    let r := fun s => jetStandardBase (σ := Fin d) φ (A s) (D s) (hn s)
    (∀ j : Option S × Fin 2, ∃ x y b : PowerSeries R,
      (let z := jetLongNumerator (a₁ j.1) (a₃ j.1) (b₂ j.1) x y b
       Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z 0))
        (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r j.1).c (r j.1).B (r j.1).α (r j.1).β)) ∧
      σ (a.W j) = i (PowerSeries.constantCoeff x) + i (PowerSeries.constantCoeff (b₂ j.1))/12 ∧
      σ (a.W' j) = 2*i (PowerSeries.constantCoeff y) + i (PowerSeries.constantCoeff (a₁ j.1))*i (PowerSeries.constantCoeff x) + i (PowerSeries.constantCoeff (a₃ j.1)) ∧
      σ (a.B j) = i (PowerSeries.constantCoeff b) + i (PowerSeries.constantCoeff (a₁ j.1))/2 ∧
      σ (a₁v.W j) = e x + e (b₂ j.1)/12 ∧
      σ (a₁v.W' j) = 2*e y + e (a₁ j.1)*e x + e (a₃ j.1) ∧
      σ (a₁v.B j) = e b + e (a₁ j.1)/2) →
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
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r j.1).c (r j.1).B (r j.1).α (r j.1).β)) := by
  intro r pointwise
  choose x y b h using pointwise
  exact ⟨Ω,G,inferInstance,inferInstance,inferInstance,inferInstance,a₁,a₃,b₂,x,y,b,hx,
    fun j => (h j).2.1,fun j => (h j).2.2.1,fun j => (h j).2.2.2.1,hx₁,
    fun j => (h j).2.2.2.2.1,fun j => (h j).2.2.2.2.2.1,fun j => (h j).2.2.2.2.2.2,
    fun j => (h j).1⟩
#print axioms manyPairMovingGeometry
end
end Q484.JointCrystal
