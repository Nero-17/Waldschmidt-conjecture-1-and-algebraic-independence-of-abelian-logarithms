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


theorem hpSignedManyWideDyadicMarked {I K : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
    [Field K] [NumberField K] {d : ℕ}
    (E₀ : I → EllipticChart J₀) (e : AnalyticIndex J₀ ≃ Fin d)
    (P₀ : Matrix (Fin d) (Fin d) ℂ) (s : Fin d → Bool)
    (M₁ : Matrix (Fin d) (Fin d) ℂ)
    (hM₁ : ∀ l, algebraicMatrix e (fun i j => (E₀ i).ζ ((E₀ i).q i j)) (fun i j => (E₀ i).q i j) P₀ s *ᵥ symbolDirections M₁ l = flipLabel s (Pi.single l 1))
    (hP : IsUnit P₀.det) (htor : modeTorColumns P₀ e)
    (Λ η : I → ℤ × ℤ →+ ℂ)
    (periods : I → FW.Periods)
    (fw : ∀ i, FW.OneVariable (periods i) (hpPoleMarks (E₀ i) i)) (hadd : ∀ i, FW.Addition (periods i) (E₀ i) i (hpPoleMarks (E₀ i) i))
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
    (g₂ : I → K) (Y : ∀ i, J₀ i → K) (imag : K)
    (k p v b c : ℕ) (T : ℝ) (hk : 2 ≤ k) (hp : 2 ≤ p) (hv : 154 ≤ v)
    (hb : v+3 ≤ b) (ht : max ⌈T⌉₊ (k+66+2) + 1 ≤ b) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)] (F : Type) [Field F] [Algebra K F]
    (τ : F →+* ℂ) (ζ : F), τ ζ = ZMod.stdAddChar (1 : ZMod (m^k)) →
    τ (algebraMap K F imag) = Complex.I → (∀ i, τ (algebraMap K F (g₂ i)) = (E₀ i).g₂) →
    (∀ i j, τ (algebraMap K F (Y i j)) = (E₀ i).Y ((E₀ i).q i j)) →
    ∀ (ok : Multiplicative (Fin d → ZMod (m^k)) → Prop)
    (values : Multiplicative (Fin d → ZMod (m^k)) → Values (F := F) J₀)
    (Cdel pack C₀ : ℝ),
    let w := b+7
    let R := smoothR m

    let Z := periodForms e P₀ s
    let M := fun _ : Fin k => M₁
    let W := fun i => frameManyW g₂ Y (signedFrame (L := K) e s i)
    let point := fun x => MarkedProjection.point (ok x) (values x)
    (m:ℝ) ≤ pack → pack * R^(w+v+50) ≤ (m:ℝ)^2 → ((w+v+50:ℕ):ℝ) ≤ C₀ →
    1 + 2 * ((c+2 : ℕ) : ℝ) ≤ Cdel*R →
    (∀ x, ok x → GridManyValues τ (values x) Z E₀
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ))) →
    (∀ x, (∀ i, ∀ u ∈ hpPoleMarks (E₀ i) i, ∀ t, Z.z i (hpComplexCenter x) - u ≠ FW.period (periods i) t) → ok x) →
    WideDyadicOutput τ ζ imag W M point w c T Cdel pack C₀ := by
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
  filter_upwards [hpSignedManyWideDyadicActual E₀ e P₀ s M₁ hM₁ hP htor Λ η periods S fw hadd sigma
    columns period_eq zeros (fun i => hpPoleOrigin (E₀ i) i) (fun i j => (hpPoleSigns (E₀ i) i j).2)
    (fun i => hpPoleDistinctAt (E₀ i) (periods i) (π i) (period i) i (free i))
    axes g₂ Y imag k p v b c T hk hp hv hb ht,
    A.manyPhysical E₀ periods S (fun i => (sigma i).simple) zeros (fun i => hpPoleOrigin (E₀ i) i)
      (fun i => hpPoleSigns (E₀ i) i) add hv] with m hm hphys
  intro inst F f alg τ ζ hζ hi h₂ hY ok values Cdel pack C₀ w R Z M W point
    hpack hpack' hC₀ hreserve hval hok
  exact hm F τ ζ hζ hi h₂ hY ok values Cdel pack C₀ hpack hpack' hC₀ hreserve hval hok hphys
#print axioms hpSignedManyWideDyadicMarked
end Q484.Height

