import Q484.SingleCrystal.StreamDirectionActual
import Q484.JointCrystal.ManyDirectionNodeCompose
import Q484.HeightFull.ChosenArchMass
namespace Q484.CompareFull
open Q484.JointCrystal Q484.CrystalFull Q484.Readout Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical NumberField
noncomputable section
variable {V K S I J : Type} [Field K] [NumberField K] {d r D : ℕ}

theorem streamGridDen (P : (Fin r → Fin d) → MvPolynomial V ℚ) :
    ∃ b : ℕ, 0 < b ∧ ∀ (F : Type) [Field F] [NumberField F] (i : Fin r → Fin d),
      clearsGrid b (MvPolynomial.map (algebraMap ℚ F) (P i)) := by
  let T : Matrix (Fin r → Fin d) (Fin r → Fin d) (MvPolynomial V ℚ) := Matrix.of fun i _ => P i
  obtain ⟨b,L,hb,hL⟩ := Q484.General.clear_matrix T
  refine ⟨b,hb,?_⟩
  intro F _ _ i
  refine ⟨MvPolynomial.map (Int.castRingHom (𝓞 F)) (L i i), ?_⟩
  have e : (algebraMap ℚ F).comp (Int.castRingHom ℚ) =
      (algebraMap (𝓞 F) F).comp (Int.castRingHom (𝓞 F)) := by
    ext <;> simp
  have h := congrArg (MvPolynomial.map (algebraMap ℚ F)) (hL i i)
  rw [map_map,e,map_nsmul,nsmul_eq_mul] at h
  rw [map_map,map_natCast]
  exact h.symm

def streamGridData (P : (Fin r → Fin d) → MvPolynomial (MarkParam I J) ℚ)
    (K : Type) [Field K] [NumberField K] : StreamDirectionData I J K r d where
  coeff := fun i => MvPolynomial.map (algebraMap ℚ K) (P i)
  degree := Finset.univ.sup fun i => (P i).totalDegree
  denominator := (streamGridDen P).choose
  mass := ∑ i, nodeMass (Algebra.ofId ℚ ℂ) 1 (P i)
  pos := (streamGridDen P).choose_spec.1
  deg := by
    intro i
    simp only [totalDegree,support_map_of_injective _ (algebraMap ℚ K).injective]
    exact Finset.le_sup (f:=fun j => (P j).totalDegree) (Finset.mem_univ i)
  clear := (streamGridDen P).choose_spec.2 K
  bound := by
    intro σ i
    rw [nodeMass_base]
    exact Finset.single_le_sum (f:=fun j => nodeMass (Algebra.ofId ℚ ℂ) 1 (P j))
      (fun _ _ => nodeMass_pos₀ _ _ _) (Finset.mem_univ i)

variable [Fintype S] [DecidableEq S] (h : Fin d ≃ Letter S)
    (lift : S × Fin 5 → MarkParam I J) (r : ℕ)
    (p : MvPolynomial (Empty ⊕ Slots S) ℚ) (a : ManyNode S D)

def streamDirectionGrid (K : Type) [Field K] [NumberField K] : StreamDirectionData I J K (2*r) d :=
  streamGridData (fun i => rename lift (manyDirectionNodeCompose h r p a ℚ i)) K

theorem streamDirectionGrid_coeff (i : Fin (2*r) → Fin d) :
    (streamDirectionGrid h lift r p a K).coeff i =
      rename lift (manyDirectionNodeCompose h r p a K i) := by
  change MvPolynomial.map (algebraMap ℚ K) (rename lift (manyDirectionNodeCompose h r p a ℚ i)) = _
  rw [map_rename]
  apply congrArg (rename lift)
  simp [manyDirectionNodeCompose,manyDirectionPolynomial,manyWordPolynomial,pureCoordinates,
    manyDirection,Matrix.one_apply,apply_ite,MvPolynomial.map_id]

#print axioms streamGridData
#print axioms streamDirectionGrid_coeff
end
end Q484.CompareFull
