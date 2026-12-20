import Q484.JointCrystal.PairDiscErrorN7
import Q484.JointCrystal.PairCharacterExactN7
open Filter Topology
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Filter Q484.Smooth Q484.Tensor Q484.Scales Q484.Compression Q484.Readout Q484.CompareFull Q484.Local
open Q484.Stopping Q484.Corners Q484.PositiveSection
open scoped Classical
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency true
open Q484.SingleCrystal Q484.HeightGrid IsDedekindDomain NumberField
open scoped NumberField
set_option maxHeartbeats 7500000
open Q484.General Q484.Mixed Q484.Crystal Q484.JointCrystal Q484.CrystalFull Q484.TraceNext Q484.HeightFull
open Q484.Arch Matrix
theorem pairDiscSupportN7 {k d m N J₀ bad : ℕ} [NeZero N] {β G K : Type} [Fintype β]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    (τ : K →ₐ[ℚ] ℂ) (ζ : Kˣ) (hζ : τ (ζ : K) = ZMod.stdAddChar (1 : ZMod N))
    (label : G ≃ (Fin d → ZMod N)) (hm : ∀ x y, label (x*y) = label x + label y)
    (V : Matrix (Fin d) (Fin d) ℂ)
    (a : BoundedFrequency d m → G → (Fin d → ℕ) → K)
    (F : BoundedFrequency d m → G → (Fin d → ℂ) → ℂ)
    (skipped : Finset G) (budget : Fintype.card (JetIndex d J₀) * skipped.card ≤ bad)
    {r R B : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hrR : r < R) (hB : 0 ≤ B)
    (hs : ∀ u g, g ∉ skipped → ∀ᶠ ξ in 𝓝 (0 : Fin d → ℂ),
      HasSum (fun α => τ (a u g α) * ∏ j, ξ j ^ α j) (F u g ξ)) :
    let E := fun (u : BoundedFrequency d m) (g : G) (ξ : Fin d → ℂ) =>
      F u g ξ - ZMod.stdAddChar (dotProduct (fun i => -(u.val i : ZMod N)) (label g)) *
        Complex.exp (∑ j, (V *ᵥ (fun i => -(u.val i : ℂ))) j * ξ j)
    (∀ u g, g ∉ skipped → ∀ v : Fin d → ℂ, (∀ j, ‖v j‖ = 1) →
      DifferentiableOn ℂ (fun t : ℂ => E u g (t • v)) (Metric.ball 0 R)) →
    (∀ u g, g ∉ skipped → ∀ ξ, ‖ξ‖ ≤ r → ‖E u g ξ‖ ≤ B) →
    ∃ χ : G → G →* Kˣ, (∀ b g, (χ b g : Kˣ) = ζ ^ (dotProduct (label b) (label g)).val) ∧
    ∀ (s : Fin k × β) u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (productJet J₀ (a u)).map τ.toRingHom =
      frequencyIdeal τ.toRingHom (fun _ : Fin k × β => χ) (fun _ => label) (fun _ => label.bijective) (fun _ => V) J₀ s u + A + E ∧
      A.rank ≤ bad ∧ (∀ i : JetIndex d J₀ × G, i.2 ∉ skipped → ∀ j, A i j = 0) ∧ ∀ i j, ‖E i j‖ ≤ B / r^J₀ := by
  intro E hd hb
  have hp (t : ZMod N) : τ ((ζ ^ t.val : Kˣ) : K) = ZMod.stdAddChar t := by
    rw [Units.val_pow_eq_pow_val, map_pow, hζ]
    have aux (n : ℕ) : ZMod.stdAddChar (1 : ZMod N) ^ n = ZMod.stdAddChar (n : ZMod N) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, Nat.cast_succ, AddChar.map_add_eq_mul]
    rw [aux, ZMod.natCast_zmod_val]
  let χ : G → G →* Kˣ := fun b =>
    { toFun := fun g => ζ ^ (dotProduct (label b) (label g)).val
      map_one' := by
        have h : label 1 = 0 := by simpa using (hm 1 1).symm
        simp [h]
      map_mul' := by
        intro x y
        apply Units.ext
        apply (show Function.Injective (fun t : K => τ t) from τ.injective)
        dsimp only
        rw [Units.val_mul, map_mul τ, hp, hp, hp, hm x y, dotProduct_add, AddChar.map_add_eq_mul] }
  refine ⟨χ, fun _ _ => rfl, ?_⟩
  intro s u
  let v := fun i : Fin d => -(u.val i : ZMod N)
  let w := V *ᵥ (fun i => -(u.val i : ℂ))
  let ψ := fun g => τ (globalShiftChar χ label label.bijective v g : K)
  have hψ (g : G) : ψ g = ZMod.stdAddChar (dotProduct v (label g)) := by
    let e := Equiv.ofBijective label label.bijective
    have h : label (e.symm v) = v := e.apply_symm_apply v
    change τ ((ζ ^ (dotProduct (label (e.symm v)) (label g)).val : Kˣ) : K) = _
    rw [hp,h]
  have good (g : G) (hx : g ∉ skipped) (α : Fin d → ℕ)
      (hα : Q484.Smooth.jetDegree α < J₀) :
      ‖τ.toRingHom (a u g α) - stationJetCoeff ψ (fun _ => w) g α‖ ≤ B / r^J₀ := by
    unfold stationJetCoeff
    rw [hψ]
    have he := pairDiscErrorN7 (fun j => τ (a u g j)) (F u g)
      (ZMod.stdAddChar (dotProduct (fun i => -(u.val i : ZMod N)) (label g)))
      (V *ᵥ (fun i => -(u.val i : ℂ))) hr hrR (hs u g hx) (hd u g hx) (hb u g hx) α
    exact he.trans (div_le_div_of_nonneg_left hB (by positivity)
      (pow_le_pow_of_le_one hr.le hr' (Nat.le_of_lt hα)))
  change ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
    (physicalRegister J₀ (a u)).map τ.toRingHom = globalShiftLetter J₀ ψ w + A + E ∧
    A.rank ≤ bad ∧ (∀ i : JetIndex d J₀ × G, i.2 ∉ skipped → ∀ j, A i j = 0) ∧
    ∀ i j, ‖E i j‖ ≤ B / r^J₀
  let S := (Finset.univ : Finset (JetIndex d J₀)) ×ˢ skipped
  let Z := (physicalRegister J₀ (a u)).map τ.toRingHom - globalShiftLetter J₀ ψ w
  have hε : 0 ≤ B / r^J₀ := by positivity
  refine ⟨Z - Q484.MovingCompare.eraseRows S Z, Q484.MovingCompare.eraseRows S Z, ?_, ?_, ?_, ?_⟩
  · unfold Z
    abel
  · refine le_trans ?_ budget
    have hS : S.card = Fintype.card (JetIndex d J₀) * skipped.card := by simp [S]
    rw [← hS]
    apply rank_rows
    intro i hi j
    simp [Q484.MovingCompare.eraseRows, hi]
  · intro i hi j
    have h : i ∉ S := by simpa [S] using hi
    simp [Q484.MovingCompare.eraseRows,h]
  · intro i j
    by_cases hi : i ∈ S
    · simpa [Q484.MovingCompare.eraseRows,hi] using hε
    have hg : i.2 ∉ skipped := by simpa [S] using hi
    simp only [Q484.MovingCompare.eraseRows, Matrix.of_apply, if_neg hi]
    exact physicalRegister_pair J₀ (a u) (stationJetCoeff ψ (fun _ => w)) i j
      (fun x y => ‖τ.toRingHom x - y‖ ≤ B / r^J₀) (by simpa using hε) (good i.2 hg)

#print axioms pairDiscSupportN7
end Q484.MovingCompare

