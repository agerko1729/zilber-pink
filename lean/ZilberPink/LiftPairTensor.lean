import ZilberPink.CuspSymmetryTuple
import ZilberPink.CuspTensorTransport
import ZilberPink.JointCuspExtension
import ZilberPink.CuspEquationsPowers
import ZilberPink.LiftPairIntegral

/-!
# Filling the locus where a member of a prescribed set fixes the filtration

The existence test must descend through the exponential map. Its individual
witnesses may depend on the branch of the logarithm.
-/

namespace ZilberPink.Coordinates.JointCusp

open Set Function Filter ComplexGerms HalfplaneProduct PeriodSymmetry CuspSymmetry Twist
open scoped Matrix.Norms.Elementwise Topology
noncomputable section

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {e : Fin k → RationalChange r}

theorem Pencils.zerosAt_fixes (h : Pencils w a Q H (fun i => (e i).l))
    (he : ∀ i, (e i).integral) (hk : 0 < k)
    {S : Set (RationalChange r)} (hQ : ∀ E ∈ S, E ∈ isometries Q) (hI : ∀ E ∈ S, E.integral)
    {R : Vec k × Vec d → Prop} (hR : ∀ x ∈ region k d,
      R (down x.1,x.2) ↔ ∃ E ∈ S, Fixes a (H x) E) :
    ZerosAt {x | divisor x = 0 ∨ R x} 0 := by
  classical
  obtain ⟨D,K,hD,hc⟩ := exists_code w a (h.marked _ (base k d).property).1.nondegenerate
  let v := fun (u : S) (_ : Unit) => mark w (u.val.l * D)
  let L := fun (_ : S) (_ : Vec k × Vec d) (_ : Vec k) => True
  have hv : Injective v := by
    intro u t ht
    exact Subtype.ext (RationalChange.eq_of_left_eq (hD.mul_right_cancel (mark_injective w (congrFun ht ()))))
  have hb (u : S) := hc u.val (hI _ u.property) (hQ _ u.property)
  let T := fun i => RationalChange.tensorChange 2 1 w (e i)
  have ht : Pencils 0 (tag 2 1 w a) (liftRep 2 1 w Q) (rep 2 1 w ∘ H) (fun i => (T i).l) :=
    h.tensor 2 1
  obtain ⟨m,N,hm,hn,he',_⟩ := ht.exists_logs (fun i => RationalChange.tensorChange_integral 2 1 w (he i))
  let G := fun x : Vec k × Vec d => rep 2 1 w (H (scale m x.1,x.2))
  have hs : Pencils 0 (tag 2 1 w a) (liftRep 2 1 w Q) G (fun i => NormedSpace.exp (N i)) := ht.scaled hm he'
  obtain ⟨F,hF⟩ := hs.exists_unwinds hn hk
  obtain ⟨A,hA,ha⟩ := hs.projection_test v L hn hF hk hv K
    (fun u _ => (hb u).1) (fun u _ => (hb u).2.1)
    (fun _ _ => ⟨∅,by simp,.of_forall (by simp [L])⟩) (fun _ _ _ _ _ => Iff.rfl)
  apply descend_powers m hm
  refine ((ZerosAt.zero (analytic_divisor 0)).union hA).congr ?_
  filter_upwards [ha,all_branches] with x ha hx
  change divisor x = 0 ∨ x ∈ A ↔ divisor (power m x.1,x.2) = 0 ∨ R (power m x.1,x.2)
  have hd : divisor (power m x.1,x.2) ≠ 0 ↔ divisor x ≠ 0 := by
    rw [divisor_ne,divisor_ne]
    exact forall_congr' fun i => ⟨fun hn he => hn (by simp [power,he,(hm i).ne']),pow_ne_zero _⟩
  by_cases hx' : divisor x = 0
  · have hh : divisor (power m x.1,x.2) = 0 := not_ne_iff.mp (fun hn => hd.mp hn hx')
    simp only [hx',hh,true_or]
  simp only [hx',hd.mpr hx',false_or]
  have heq (z : Vec k) (hz : down z = x.1) : tupleTest v L (tag 2 1 w a) G x z ↔ R (power m x.1,x.2) := by
    have hh := hx hx' z hz
    have hz' : (scale m z,x.2) ∈ region k d := ⟨scale_mem hm hh.1,hh.2⟩
    have hp := (h.marked _ hz').1
    have hr := hR _ hz'
    rw [down_scale,hz] at hr
    rw [hr]
    constructor
    · rintro ⟨u,hu,_⟩
      exact ⟨u.val,u.property,((hb u).2.2 _ hp).mp (hu ())⟩
    rintro ⟨u,hu,hf⟩
    exact ⟨⟨u,hu⟩,fun _ => ((hb ⟨u,hu⟩).2.2 _ hp).mpr hf,True.intro⟩
  constructor
  · intro hy
    obtain ⟨z,hz,ht⟩ := (ha hx').2 hy
    exact (heq z hz).mp ht
  intro hy
  exact (ha hx').1 ((heq _ (down_lifts (divisor_ne.mp hx'))).mpr hy)

end
end ZilberPink.Coordinates.JointCusp
