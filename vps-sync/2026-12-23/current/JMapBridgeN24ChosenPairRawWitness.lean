import JMapBridgeN18KummerChosenDivision
import JMapBridgeN19OrbitRawWitness
import Q484.JointCrystal.CurveKummer
import Q484.JointCrystal.CurveKummerSign

namespace Q484.PackSeven
open Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
open Q484.Crystal MvPolynomial Matrix
attribute [local instance] primeFact
set_option maxHeartbeats 2000000

/- At N24action before N24stop, use the original two curves over K_N and
their common extension L. Replace P,q,hq,step,div,finiteIndex,large by
the marked tower data, basis,b₀,lift by the two pure representations and
their simultaneous lift. Supply dual for the original ρ from torsion
duality at the chosen division points. Use the original geometric w,
period U, duplicated columns and prime nonvanishings. Recheck that call
when these parameters have been discharged. -/
theorem n24ChosenPairRawWitness {I K : Type} [LinearOrder I] [Fintype I] [Field K]
    (E E₀ : WeierstrassCurve.Affine K) (L : Type) [Field L] [Algebra K L]
    [DecidableEq L] [DecidableEq K]
    (P : I → E.Point) (q : Nat.Primes → ℕ → I → Point (E.baseChange L))
    (hq : ∀ l i, l.val • q l 0 i = weierstrassBasePoint E L (P i))
    (step : ∀ l n i, l.val • q l (n+1) i = q l n i)
    (ℓ : Nat.Primes)
    (basis : killedBy ℓ.val (Point (E.baseChange L)) ≃+ (ZMod ℓ.val × ZMod ℓ.val))
    (div : Function.Surjective (fun a : Point (E.baseChange L) => ℓ.val • a))
    (finiteIndex : 0 < (adelicKummerMap E L P q hq step).range.index)
    (large : (adelicKummerMap E L P q hq step).range.index < ℓ.val)
    (b₀ : killedBy ℓ.val (Point (E₀.baseChange L)) ≃+ (ZMod ℓ.val × ZMod ℓ.val))
    (lift : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod ℓ.val), A.det = 1 →
      ∃ g : L ≃ₐ[K] L, ∀ S T,
        (ellipticColumns E ℓ basis g S, ellipticColumns E₀ ℓ b₀ g T) = (A * S,T))
    (e n : (ZMod ℓ.val)) (he : e ≠ 0) (hn : n ≠ 0) (ht : (2 : (ZMod ℓ.val)) ≠ 0)
    (ρ : (curveKernelPair E E₀ L ℓ.val) →* Equiv.Perm (Col I (PairIndex I) → (ZMod ℓ.val)))
    (dual : letI := weierstrassAction E L
            ∀ (q' : I → Point (E.baseChange L)),
            (∀ i, ℓ.val • q' i = weierstrassBasePoint E L (P i)) →
            ∀ (g : curveKernelPair E E₀ L ℓ.val) (u : I → ZMod ℓ.val × ZMod ℓ.val),
            (∀ i, g.val • q' i - q' i = (basis.symm (u i)).val) →
            ∃ c : PairIndex I → ZMod ℓ.val, ∀ x, ρ g x = heisenberg e n u c x)
    (U : Matrix (Fin 2) (Fin 2) (ZMod ℓ.val)) (hU : U.det ≠ 0)
    (w : Col I (PairIndex I) → (ZMod ℓ.val)) (hs : w .scalar = U.det)
    (hm : ∀ a b, w (.moving a b) = U a b)
    (hf : ∀ a b, w (.fixed a b) = U a b) :
    letI := weierstrassAction E L
    ∃ s : (I → ZMod ℓ.val × ZMod ℓ.val) → curveKernelPair E E₀ L ℓ.val,
    (∀ u (q' : I → Point (E.baseChange L)),
      (∀ i, ℓ.val • q' i = weierstrassBasePoint E L (P i)) →
      ∀ i, (s u).val • q' i - q' i = (basis.symm (u i)).val ∧
        ∀ k : ℤ, (s u).val • (k • q' i) - k • q' i = k • (basis.symm (u i)).val) ∧
    ∃ (P Q : I → MvPolynomial (MarkIndex I (PairIndex I)) (ZMod ℓ.val))
      (R : PairIndex I → MvPolynomial (MarkIndex I (PairIndex I)) (ZMod ℓ.val)),
      (∀ i, (P i).totalDegree ≤ 1 ∧ (Q i).totalDegree ≤ 1) ∧
      (∀ j, (R j).totalDegree ≤ 1) ∧
      ∀ m : MarkIndex I (PairIndex I) → (ZMod ℓ.val),
        let u := fun i => (aeval m (P i), aeval m (Q i))
        let c := fun j => aeval m (R j)
        ∃ g : (curveKernelPair E E₀ L ℓ.val), (∀ x, ρ g x = heisenberg e n u c x) ∧
          markRescale n (ρ g w) = rawFrame U 1 m ∧
          ρ g w .scalar = U.det ∧
          (∀ a b, ρ g w (.moving a b) = U a b) ∧
          (∀ a b, ρ g w (.fixed a b) = U a b) ∧
          (∀ i a, ρ g w (.log i a) = -n * (U *ᵥ (fun b => m (.inl (i,b)))) a) ∧
          (∀ j, ρ g w (.center j) = -n * m (.inr j)) := by
  letI := weierstrassAction E L
  obtain ⟨σ,h₀,hσ⟩ := curveKummer_sign E E₀ ℓ basis b₀ lift
  obtain ⟨f,hf'⟩ := n18KummerChosenDivision E L P q hq step ℓ basis div finiteIndex large
  have pair : ∀ u : I → ZMod ℓ.val × ZMod ℓ.val,
      ∃ g : curveKernelPair E E₀ L ℓ.val, ∀ q' : I → Point (E.baseChange L),
        (∀ i, ℓ.val • q' i = weierstrassBasePoint E L (P i)) →
        ∀ i, g.val • q' i - q' i = (basis.symm (u i)).val := by
    intro u
    let v : I → ZMod ℓ.val × ZMod ℓ.val := fun i => (-(u i).1 / 2, -(u i).2 / 2)
    let g := f v
    have hsecond : curveComm σ g.val ∈ weierstrassKernel E₀ L ℓ.val := by
      letI := weierstrassAction E₀ L
      exact curveComm_second (A := Point (E₀.baseChange L)) ℓ.val σ g.val h₀
    have hfirst : curveComm σ g.val ∈ weierstrassKernel E L ℓ.val :=
      curveComm_fix ℓ.val σ g.val hσ g.property
    refine ⟨⟨curveComm σ g.val,hfirst,hsecond⟩, ?_⟩
    intro q' hq' i
    have hd : g.val • q' i - q' i = (basis.symm (v i)).val :=
      ((hf' v q' hq').2 i).1
    have hv : -(v i) - v i = u i := by
      apply Prod.ext <;> simp [v] <;> field_simp <;> ring
    change curveComm σ g.val • q' i - q' i = _
    rw [curveComm_diff ℓ.val σ g.val hσ g.property _ _ (hq' i)
      (weierstrassBasePoint_fixed E L (P i)), hd, ← hv, map_sub, map_neg]
    rfl
  choose s hs' using pair
  refine ⟨s, ?_, n19OrbitRawWitness e n he hn ht ρ ?_ U hU w hs hm hf⟩
  · intro u q' hq' i
    refine ⟨hs' u q' hq' i, fun k => ?_⟩
    rw [smul_comm (s u).val k, ← smul_sub, hs' u q' hq' i]
  · intro u
    exact ⟨s u, dual (q ℓ 0) (hq ℓ) (s u) u (hs' u (q ℓ 0) (hq ℓ))⟩

end Q484.PackSeven
