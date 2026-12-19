import ZilberPink.RiemannDescentLabel

/-!
# Invariant coordinates obtained by summation over conjugate labels
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Model

variable {P : Finset ℂ} {z : punctured P} {n : ℕ} {M : Model P n}

namespace Label

variable [PathConnectedSpace M.Ω] {u : M.layer z} {hM : M.HasConjugates} (L : Label u hM)

def moment (j : Fin (n+1)) (k : Fin L.d) (x : M.Ω) :=
  ∑ i : Fin L.d, L.node i ^ k.val * twist u hM (L.r i) (original j) x

theorem controlled (j : Fin (n+1)) (k : Fin L.d) : M.S.Controlled (L.moment j k) := by
  let p : MvPolynomial (Fin L.d) ℂ := ∑ i, MvPolynomial.C (L.node i ^ k.val) * MvPolynomial.X i
  let v (x : M.Ω) (i : Fin L.d) := twist u hM (L.r i) (original j) x
  have he : L.moment j k = fun x => MvPolynomial.eval (v x) p := by
    funext x
    simp only [moment,v,p,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
  rw [he]
  exact Sheets.Controlled.polynomial (fun i => controlled_twist u hM (L.r i) j) p

theorem exists_perm (g : loopStabilizer u) :
    ∃ e : Equiv.Perm (Fin L.d), ∀ i, L.node (e i) = g.val.val (L.node i) := by
  choose f hf using fun i => L.hits (g * L.r i)
  have he (i) : L.node (f i) = g.val.val (L.node i) := hf i
  have hi : Injective f := by
    intro i j hij
    exact L.inj (g.val.val.injective ((he i).symm.trans (hij ▸ he j)))
  exact ⟨Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩,he⟩

theorem invariant (g : loopStabilizer u) (j : Fin (n+1)) (k : Fin L.d) :
    twist u hM g (L.moment j k) = L.moment j k := by
  obtain ⟨e,he⟩ := L.exists_perm g
  funext x
  unfold twist moment
  rw [map_sum]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (Equiv.sum_comp e _)
  rw [map_mul,map_pow,← he]
  have ht := L.agrees (g := g * L.r i) (k := L.r (e i)) (he i).symm j
  rw [twist_mul] at ht
  exact congrArg (L.node (e i)^k.val * ·) (congrFun ht x)

end Label

end Model

end
end ZilberPink.RiemannCover
