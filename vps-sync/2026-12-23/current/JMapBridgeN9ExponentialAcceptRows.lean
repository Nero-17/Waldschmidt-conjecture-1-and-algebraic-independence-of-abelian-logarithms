import JMapSevenN9ReceivingExponentialRows
import Q484.Local.DiscReceivingRows
open Filter Topology

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Classical Fin.CommRing NumberField
namespace Q484.Local
open Q484.Geometry Q484.Division Q484.Readout Q484.U3Common Q484.OneEquation Q484.Mixed
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
open Q484.Main Q484.Projection.ProjectiveChart
-- N9Rows → N9Labels：在逐列入图处调用，消去另给的零行界、剪切行界及换标假设。
variable {n N : ℕ} [NeZero N]
variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
theorem n9ExponentialAcceptRows [NumberField K] [Algebra K ℂ]
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] (R : E.points) (per : Periods E R n)
    (L : IntermediateField K Ω) [NumberField L] (reps : Finset (L →ₐ[ℚ] ℂ))
    (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L)
    (rows : ∀ i : ↥reps, U10PeriodRow E Ω R per N L i.val (Q i) (a i))
    (rel : ∀ i j, GridRelabel (Q i) (Q j) (a i) (a j))
    (p : ℕ) [Fact p.Prime] (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal]
    [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (u : ↥(receivingPlaces L v₀)) (hM : A.MilneFiniteFlat) (hN : ¬ p ∣ N) :
    let v := (receivingIndex L v₀).symm u
    let B := receiveField L p v₀ v
    letI : Algebra K B := ((algebraMap L B).comp (algebraMap K L)).toAlgebra
    let σ : L →ₐ[K] B := { algebraMap L B with commutes' := fun _ => rfl }
    let r := receivingPoints E σ
    let R_B := restrictPoints E.total (fieldPointArrow K B) R
    letI : NontriviallyNormedField B :=
      { (inferInstance : NormedField B) with non_trivial := ⟨(p : B)⁻¹, by
          rw [norm_inv, receive_norm_cast L p v₀ v, inv_inv]
          exact_mod_cast (Fact.out : p.Prime).one_lt⟩ }
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace B V]
      (exp : V → E.ambientPoints B), exp 0 = 0 →
      (∀ᶠ w in 𝓝 (0 : V × V), exp (w.1 + w.2) = exp w.1 + exp w.2) →
      ∀ W : Set V, W ∈ 𝓝 0 →
      ∃ U : Set V, IsOpen U ∧ 0 ∈ U ∧ U ⊆ W ∧
      ∀ x ∈ U, exp x = R_B →
        let z := exp ((N : B)⁻¹ • x)
        (∀ c : B, ‖c‖ ≤ 1 → c • x ∈ W) ∧ (N : B)⁻¹ • x ∈ W ∧ N • z = R_B ∧
        (∀ j : ℕ, ‖(j : B) / (N : B)‖ ≤ 1 ∧ ((j : B) / (N : B)) • x ∈ W ∧
          j • z = exp (((j : B) / (N : B)) • x)) ∧
        (∃! d : ↥reps → (Fin n → ZMod N), ∀ ρ, r (Q ρ) - r (a ρ (d ρ)) = z) ∧
        (∀ (j : ℕ) (Y : E.ambientPoints B), N • Y = j • R_B →
          ∀ ρ, ∃! w, Y = j • z + r (a ρ w)) ∧
        ∀ d : ↥reps → (Fin n → ZMod N), (∀ ρ, r (Q ρ) - r (a ρ (d ρ)) = z) →
          (∀ τ, N9OffsetFamily E σ Q a τ (d τ)) ∧
          (∀ i j w (T : (Fin n → ZMod N) ≃+ (Fin n → ZMod N)), a i w = Q j - Q i →
            (∀ y, a i (T y) = a j y) → d i = T (d j) - w) ∧
          ∀ (ρ : ↥reps) {I : Type} [Fintype I] (f : A.variety.left ⟶ space I K)
            (i : I) (O : E.total.left.Opens) {J : Type} (X : J → Γ(E.total.left,O)) (H : ℝ),
          let chart := fun T : E.ambientPoints B =>
            inChart ((projectAmbient E B T).toMul.left ≫ f) i
          (∀ T : E.ambientPoints B, N • T = 0 → chart T →
            ∀ t : B, ‖t‖ ≤ 1 → rowBound E O X H (T + exp (t • x))) →
          ∀ accept : FullGrid (Fin n) N → Prop,
          (∀ y, accept y → ∀ j, chart (r (gridBlock 0 (a ρ) y j))) →
          (∀ y, r (gridBlock (Q ρ) (a ρ) y none) =
            r (gridBlock 0 (a ρ) (discShear (d ρ) y) none) +
              exp (((y.1.val : B) / (N : B)) • x)) ∧
          (∀ y, accept y → ∀ j, rowBound E O X H (r (gridBlock 0 (a ρ) y j))) ∧
          ∀ y, accept (discShear (d ρ) y) → ∀ j,
            rowBound E O X H (r (gridBlock (Q ρ) (a ρ) y j)) := by
  intro v B σ r R_B
  letI : Algebra K B := ((algebraMap L B).comp (algebraMap K L)).toAlgebra
  letI : NontriviallyNormedField B :=
    { (inferInstance : NormedField B) with non_trivial := ⟨(p : B)⁻¹, by
        rw [norm_inv, receive_norm_cast L p v₀ v, inv_inv]
        exact_mod_cast (Fact.out : p.Prime).one_lt⟩ }
  intro V inst spaceV exp h0 ha W hw
  obtain ⟨U,ho,hu,hs,loc⟩ :=
    n9ReceivingExponentialRows E Ω R per L reps Q a rows rel p v₀ u hM hN V exp h0 ha W hw
  refine ⟨U,ho,hu,hs,?_⟩
  intro x hx he z
  obtain ⟨sc,div,hz,frac,uniq,hit,coh⟩ := loc x hx he
  refine ⟨sc,div,hz,frac,uniq,hit,?_⟩
  intro d hd
  obtain ⟨off,relabel,all⟩ := coh d hd
  refine ⟨off,relabel,?_⟩
  intro ρ I fi f i O J X H chart bound accept hin
  have tors (w : Fin n → ZMod N) : N • r (a ρ w) = 0 := by
    have ht : N • w = 0 := by
      funext k
      rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
    rw [← map_nsmul, ← map_nsmul, ht, map_zero, map_zero]
  have zeroT (y : FullGrid (Fin n) N) (j) : N • r (gridBlock 0 (a ρ) y j) = 0 := by
    cases j with
    | none =>
      change N • r (y.1.val • (0 : fieldRows E.total L) + a ρ y.2.1) = 0
      rw [smul_zero, zero_add]
      exact tors _
    | some k => exact tors (y.2.2 k)
  have zeroB (y) (hy : accept y) (j) :
      rowBound E O X H (r (gridBlock 0 (a ρ) y j)) := by
    have h := bound _ (zeroT y j) (hin y hy j) 0 (by simp)
    rw [zero_smul,h0,add_zero] at h
    exact h
  have split (y : FullGrid (Fin n) N) :
      r (gridBlock (Q ρ) (a ρ) y none) =
        r (gridBlock 0 (a ρ) (discShear (d ρ) y) none) +
          exp (((y.1.val : B) / (N : B)) • x) := by
    change r (y.1.val • Q ρ + a ρ y.2.1) =
      r (y.1.val • (0 : fieldRows E.total L) + a ρ (y.2.1 + y.1.val • d ρ)) + _
    rw [smul_zero,zero_add]
    exact (all ρ y.1.val).2.2.1 y.2.1
  refine ⟨split,zeroB,?_⟩
  intro y hy j
  cases j with
  | none =>
    rw [split]
    exact bound _ (zeroT (discShear (d ρ) y) none) (hin _ hy none) _ (frac y.1.val).1
  | some k => exact zeroB (discShear (d ρ) y) hy (some k)

#print axioms n9ExponentialAcceptRows
end
end Q484.Local
