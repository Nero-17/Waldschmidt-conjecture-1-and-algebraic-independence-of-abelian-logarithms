import Q484.SingleCrystal.ChainManyPhysical
import Q484.SingleCrystal.ChainSignedManyWideDyadicActual
import Q484.HeightComplex.PoleAxes
namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor Q484.JointCrystal


theorem chainWindowMarkedData {I : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
    {d : ℕ}
    (E₀ : I → EllipticChart J₀) (e : AnalyticIndex J₀ ≃ Fin d)
    (P₀ : Matrix (Fin d) (Fin d) ℂ) (s : Fin d → Bool)
    (Λ η : I → ℤ × ℤ →+ ℂ)
    (periods : I → FW.Periods)
    (sigma : ∀ i, SigmaPeriods (E₀ i).S (Λ i) (η i))
    (columns : ∀ i (r : Fin 2) (j : Fin d),
      P₀ j (e (some (.inl (i,r)))) =
        (if j = e (some (.inl (i,0))) then Λ i (if r = 0 then (1,0) else (0,1)) else 0) +
        (if j = e (some (.inl (i,1))) then η i (if r = 0 then (1,0) else (0,1)) else 0))
    (period_eq : ∀ i k, Λ i k = FW.period (periods i) k)
    (zeros : ∀ i z, (E₀ i).S z = 0 → ∃ k, z = FW.period (periods i) k)
    {G : I → Type*} [∀ i, AddCommGroup (G i)] (π : ∀ i, ℂ →+ G i)
    (period : ∀ i k, π i (FW.period (periods i) k) = 0)
    (free : ∀ i, LinearIndependent ℤ (fun j => π i ((E₀ i).q i j)))
    (add : ∀ i j z, (E₀ i).S z ≠ 0 → ((E₀ i).X z - (E₀ i).X ((E₀ i).q i j)) *
      ((E₀ i).S z * (E₀ i).S ((E₀ i).q i j))^2 =
      -((E₀ i).S (z + (E₀ i).q i j) * (E₀ i).S (z - (E₀ i).q i j)))
    (k p v : ℕ) (hk : 2 ≤ k) (hp : 2 ≤ p) (hv : 154 ≤ v) :
    let S := fun i => hpPoleMarks (E₀ i) i
    let A := periodForms e P₀ s
    Nonempty (FW.ManyModeData E₀ e P₀ periods S) ∧
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)], ∀ ok : HpGrid d (m^k) → Prop,
    (∀ x, (∀ i, ∀ u ∈ S i, ∀ t, A.z i (hpComplexCenter x) - u ≠ FW.period (periods i) t) → ok x) →
    ManyDyadicGeometry (m:=m) (k:=k) A E₀ periods S ok p v ((smoothR m^v)⁻¹) := by
  let A := periodForms e P₀ s
  have axis (i : I) (r : Fin 2) : A.z i (Pi.single (logIndex e i r) 1) =
      if s (logIndex e i r) then -Λ i (if r = 0 then (1,0) else (0,1))
      else Λ i (if r = 0 then (1,0) else (0,1)) := by
    change (P₀ *ᵥ flipLabel s (Pi.single (logIndex e i r) 1)) (logIndex e i 0) = _
    rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single (logIndex e i r)]
    · simp [logIndex,columns,flipLabel]
    · intro j _ hj
      simp [flipLabel,Pi.single_eq_of_ne hj]
    · simp
  have axes : ∀ i, ∃ a b : Fin d, a ≠ b ∧
      ((periodForms e P₀ s).z i (Pi.single a 1) = (periods i).a ∨ (periodForms e P₀ s).z i (Pi.single a 1) = -(periods i).a) ∧
      ((periodForms e P₀ s).z i (Pi.single b 1) = (periods i).b ∨ (periodForms e P₀ s).z i (Pi.single b 1) = -(periods i).b) := by
    intro i
    refine ⟨logIndex e i 0, logIndex e i 1, by simp [logIndex], ?_, ?_⟩
    · rw [axis i 0]
      split <;> simp [period_eq,FW.period]
    · rw [axis i 1]
      split <;> simp [period_eq,FW.period]
  let S := fun i => hpPoleMarks (E₀ i) i
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (e none).isLt
  refine ⟨hpManyModeData E₀ e P₀ Λ η periods S sigma columns period_eq zeros
    (fun i => hpPoleOrigin (E₀ i) i) (fun i j => (hpPoleSigns (E₀ i) i j).2)
    (fun i => hpPoleDistinctAt (E₀ i) (periods i) (π i) (period i) i (free i)),?_⟩
  filter_upwards [hp_many_geometry_eventually (p:=p) A E₀ periods S axes hd (by omega) hv,
    A.manyPhysical E₀ periods S (fun i => (sigma i).simple) zeros (fun i => hpPoleOrigin (E₀ i) i)
      (fun i => hpPoleSigns (E₀ i) i) add hv] with m hg hphys
  intro inst ok hok
  exact hg k (by omega) ok hok hphys
#print axioms chainWindowMarkedData
end Q484.Height
