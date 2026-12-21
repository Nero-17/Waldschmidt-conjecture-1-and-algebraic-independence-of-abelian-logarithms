import Q484.Crystal.ExceptionDeuringReadJointN7
import Q484.CrystalFull.TransportTorsorInfinityRead25

namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull MvPolynomial
universe u

theorem firstDeuringRealInfinityN7 {k : Type u} [Field k]
    (X : WeierstrassCurve.Affine k) (hy : traceGenericY X ≠ 0)
    (d : pdInfinityRing X) (hd : d ≠ 0)
    (V : Type u) [CommRing V] [Algebra (pdInfinityRing X) V] [IsLocalization.Away d V]
    {U : Type u} [CommRing U] (c : k →+* U) (g : U →+* V)
    (t z : U)
    (hc : ∀ a, g (c a) = algebraMap (pdInfinityRing X) V (algebraMap k (pdInfinityRing X) a))
    (ht : g t = algebraMap (pdInfinityRing X) V (traceFrobT X))
    (hz : g z = algebraMap (pdInfinityRing X) V (traceFrobZ X)) :
    ∃ r : V →+* X.FunctionField, Function.Injective r ∧
      ∀ P : MvPolynomial (Fin 2) k,
        r (g (eval₂Hom c ![t,z] P)) =
          eval₂Hom (algebraMap k X.FunctionField)
            ![traceGenericX X / traceGenericY X, (traceGenericY X)⁻¹] P := by
  obtain ⟨r,inj,rt,rz,rc,_⟩ := torsorInfinityRead25 X hy d hd V
  refine ⟨r,inj,?_⟩
  intro P
  have h (i : Fin 2) : r (g (![t,z] i)) =
      ![traceGenericX X / traceGenericY X, (traceGenericY X)⁻¹] i := by
    fin_cases i
    · exact (congrArg r ht).trans rt
    · exact (congrArg r hz).trans rz
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval₂Hom_C, hc, rc]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval₂Hom_X', hp, h]

theorem firstDeuringRealInfinityPairN7 {k U W V : Type*} [CommRing k]
    [CommRing U] [CommRing W] [CommRing V]
    (c : k →+* U) (b : k →+* W) (g : U →+* V) (j : W →+* V)
    (t z : U) (s w : W) (hc : ∀ a, g (c a) = j (b a))
    (ht : g t = j s) (hz : g z = j w) (P : MvPolynomial (Fin 2) k) :
    g (eval₂Hom c ![t,z] P) = j (eval₂Hom b ![s,w] P) := by
  have h (i : Fin 2) : g (![t,z] i) = j (![s,w] i) := by
    fin_cases i
    · exact ht
    · exact hz
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval₂Hom_C, hc]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval₂Hom_X', hp, h]

#print axioms firstDeuringRealInfinityN7
#print axioms firstDeuringRealInfinityPairN7
end Q484.Crystal.NeroFirstCopy
