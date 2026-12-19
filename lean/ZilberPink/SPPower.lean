import ZilberPink.SPModelObj
import ZilberPink.SPSmooth
import ZilberPink.SPSlots

/-!
# Segre powers with a fixed parameter

Each new slot is the second factor of a Segre product. In the
list of coordinates this slot is placed at the head.
-/

namespace ZilberPink.Coordinates.ModelObj

open ProjectiveModel

variable (D B : ModelObj)

/-- The product carries the topology of the Segre model. -/
noncomputable def product : ModelObj where
  X := D.M.Product B.M
  n := D.n * B.n
  M := D.M.segre B.M
  smooth := D.M.smooth_segre B.M D.smooth B.smooth

noncomputable def power : ℕ → ModelObj
  | 0 => D
  | i + 1 => (power i).product B

noncomputable def pack : (i : ℕ) → (D.power B i).X → FiberPower.Points D.X B.X
  | 0, x => (x, [])
  | i + 1, x => FiberPower.extend (pack i x.fst) x.snd

@[simp] theorem pack_zero (x : D.X) : D.pack B 0 x = (x, []) := rfl

@[simp] theorem pack_succ (i : ℕ) (x : (D.power B (i + 1)).X) :
    D.pack B (i + 1) x = FiberPower.extend (D.pack B i x.fst) x.snd := rfl

@[simp] theorem pack_length (i : ℕ) (x : (D.power B i).X) : (D.pack B i x).2.length = i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Nat.succ (ih x.fst)

theorem pack_injective (i : ℕ) : Function.Injective (D.pack B i) := by
  induction i with
  | zero => exact fun _ _ h => congrArg Prod.fst h
  | succ i ih =>
    intro x y h
    have he := List.cons.inj (congrArg Prod.snd h)
    have hf := congrArg Prod.fst h
    exact Product.ext (ih (Prod.ext hf he.2)) he.1

theorem exists_pack (i : ℕ) (u : FiberPower.Points D.X B.X) (h : u.2.length = i) :
    ∃ x : (D.power B i).X, D.pack B i x = u := by
  obtain ⟨d, l⟩ := u
  change l.length = i at h
  subst i
  induction l with
  | nil => exact ⟨d, rfl⟩
  | cons b l ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨Product.mk x b, congrArg (fun u => FiberPower.extend u b) hx⟩

noncomputable def param (i : ℕ) (x : (D.power B i).X) : D.X := (D.pack B i x).1

noncomputable def slot : (i : ℕ) → Fin i → (D.power B i).X → B.X
  | 0 => Fin.elim0
  | i + 1 => Fin.cases (fun x => x.snd) fun j x => slot i j x.fst

theorem pack_param (i : ℕ) (x : (D.power B i).X) : (D.pack B i x).1 = D.param B i x := rfl

theorem pack_slots (i : ℕ) (x : (D.power B i).X) :
    (D.pack B i x).2 = List.ofFn (fun j => D.slot B i j x) := by
  induction i with
  | zero => simp [pack]
  | succ i ih =>
    rw [List.ofFn_succ]
    exact congrArg (List.cons x.snd) (ih x.fst)

theorem param_regular (i : ℕ) : (D.power B i).M.RegularInCharts D.M (D.param B i) := by
  induction i with
  | zero => exact D.M.regular_id
  | succ i ih => exact ih.comp ((D.power B i).M.regular_fst B.M)

theorem slot_regular (i : ℕ) (j : Fin i) : (D.power B i).M.RegularInCharts B.M (D.slot B i j) := by
  induction i with
  | zero => exact j.elim0
  | succ i ih =>
    refine Fin.cases ?_ (fun l => ?_) j
    · exact (D.power B i).M.regular_snd B.M
    · exact (ih l).comp ((D.power B i).M.regular_fst B.M)

end ZilberPink.Coordinates.ModelObj
