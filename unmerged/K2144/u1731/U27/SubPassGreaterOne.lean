import Q484.Unnumbered.AppAActualBasisN6
import Q484.Unnumbered.AppASatN6
import Q484.Unnumbered.AppALatticeJoinN6
import Q484.Unnumbered.AppAEuclideanN6

namespace Q484.Tensor
open Q484.Stopping Q484.MovingCompare
open scoped Classical
local notation "J₉" => Fin 3 × Fin 3

theorem subBasisGreaterOne {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (e : Option κ ≃ J₉) (W : Submodule ℚ (J₉ → ℚ))
    (T : AddSubgroup (lattice W)) (v : Module.Basis (Fin n) ℤ T) :
    LinearIndependent ℂ (fun j => integralForm ℂ (fun i => (v j).val.val (e i))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  by_contra hj
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ hj
  have hmul (r : ℤ) (u : ℂ) : f (u*r) = f u * r := by
    simpa [zsmul_eq_mul,mul_comm] using map_zsmul f r u
  have eq (k : J₉) : ∑ i, f (c i) * ((v i).val.val k : ℚ) = 0 := by
    have h : ∑ i, c i * ((v i).val.val k : ℂ) = 0 := by
      simpa [LinearMap.sum_apply,integralForm_apply,Pi.single_apply] using
        LinearMap.congr_fun hc (Pi.single (e.symm k) 1)
    have hh := congrArg f h
    rw [map_sum,map_zero] at hh
    simp_rw [hmul] at hh
    exact hh
  let d : ℤ := ∏ i, ((f (c i)).den : ℤ)
  have hd : 0 < d := Finset.prod_pos fun i _ => by exact_mod_cast (f (c i)).den_pos
  have hdiv (i : Fin n) : ((f (c i)).den : ℤ) ∣ d :=
    Finset.dvd_prod_of_mem (fun k => ((f (c k)).den : ℤ)) (Finset.mem_univ i)
  choose t ht using hdiv
  let z : Fin n → ℤ := fun i => (f (c i)).num * t i
  have hz (i : Fin n) : (d : ℚ) * f (c i) = (z i : ℚ) := by
    simp only [z,ht i,Int.cast_mul,Int.cast_natCast]
    rw [show ((f (c i)).den : ℚ) * t i * f (c i) =
      f (c i) * (f (c i)).den * t i by ring,Rat.mul_den_eq_num]
  have he : ∑ i, z i • v i = 0 := by
    apply Subtype.ext
    change T.subtype (∑ i, z i • v i) = T.subtype 0
    rw [map_sum, map_zero]
    simp only [map_zsmul]
    apply Subtype.ext
    funext k
    apply Int.cast_injective (α := ℚ)
    change ((↑(∑ i, z i • (v i).val : lattice W) : J₉ → ℤ) k : ℚ) = ((↑(0 : lattice W) : J₉ → ℤ) k : ℚ)
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, Int.cast_sum,
      Int.cast_mul, Int.cast_zero, ← hz, mul_assoc, ← Finset.mul_sum, eq, mul_zero]
  have h := hz j
  rw [hf,mul_one,Fintype.linearIndependent_iff.mp v.linearIndependent z he j,Int.cast_zero] at h
  exact hd.ne' (by exact_mod_cast h)

theorem subPassGreaterOne {κ : Type} [Fintype κ] [DecidableEq κ]
    {n N m B : ℕ} [NeZero N] (e : Option κ ≃ J₉) (he : e none = (0,0))
    (W : Submodule ℚ (J₉ → ℚ)) (T : AddSubgroup (lattice W)) (v : Module.Basis (Fin (n+1)) ℤ T)
    (hb : ∀ i j, ((v i).val.val j).natAbs ≤ B)
    (S : AddSubgroup (J₉ → ZMod N)) [Fintype S] (hm : S.index = m) (b : ℂ)
    (U : Matrix (Multiplicative (J₉ → ZMod N)) (Multiplicative S × Fin m) ℂ)
    (hU : U * sampleJets (latticePair S)
      (latticeNode (fun i : J₉ => sepZ (2*Real.pi*Complex.I) b i.1 i.2)) m = 1)
    (g : (J₉ → ZMod N) ≃+ (J₉ → ZMod N)) (M : Matrix (Fin 3) (Fin 3) (ZMod N))
    (hg : ∀ x i j, g x (i,j) = ∑ k, ∑ l, M i k * M j l * x (k,l))
    (hi : 1 < (S.map g.toAddMonoidHom ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index)
    (hp : B^(n+1) ≤ (S.map g.toAddMonoidHom ⊔ T.map ((reduceIntegral N).comp (lattice W).toAddSubgroup.subtype)).index)
    (z : ℤ) (hd : let H := (2 : ℤ)^⌊(19/20 : ℝ) * (Real.log m / Real.log 2)⌋₊ - 1
      Metric.infDist (WithLp.toLp 2 (fun i => (sepZ (2*Real.pi*Complex.I) z -
        (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) (e i).1 (e i).2))
        ((appAEuclideanMapN6 (fun j i => (v j).val.val (e i))).range : Set _) ≤ 1 / 2^m) :
    Nonempty (SublatticeSideTest κ m z ((2 : ℤ)^⌊(19/20 : ℝ) * (Real.log m / Real.log 2)⌋₊ - 1)) := by
  dsimp only at hd
  obtain ⟨s,_,hs⟩ := (appAEuclideanN6 _ _ hd).2
  have hsym : (sepZ (2*Real.pi*Complex.I) b).transpose = sepZ (2*Real.pi*Complex.I) b := by
    ext i j
    simp only [Matrix.transpose_apply, sepZ, Matrix.of_apply, mul_comm]
  exact ⟨⟨e,he,N,inferInstance,S,hm,_,hsym,inferInstance,⟨U,hU⟩,
    g,M,hg,n,B,_,subBasisGreaterOne e W T v,fun i j => hb i (e j),_,
    appALatticeJoinN6 e W (fun i => (v i).val),hi,T.map ((reduceIntegral N).comp (lattice W).toAddSubgroup.subtype),hp,s,hs⟩⟩

#print axioms subBasisGreaterOne
#print axioms subPassGreaterOne
end Q484.Tensor

