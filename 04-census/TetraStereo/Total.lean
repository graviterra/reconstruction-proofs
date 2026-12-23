module
public import TetraStereo.Interval
@[expose] public section
/-! Graviterra · Kernel reduction of 140 separate interval counts. -/
namespace Graviterra.Sieve
set_option maxHeartbeats 40000000
set_option maxRecDepth 10000

private def Checked (s : Root) (n m : ℕ) : Prop :=
  0 < s.p ∧ fast s false = n ∧ fast s true = m

private def Counts (r : List Root) (n m : ℕ) : Prop :=
  census false r = n ∧ census true r = m

private theorem start : Counts [] 0 0 := ⟨rfl,rfl⟩

private theorem add {s : Root} {r : List Root} {x y n m : ℕ}
    (a : Checked s x y) (b : Counts r n m) : Counts (s::r) (x+n) (y+m) := by
  constructor
  · change count s false (rows s) + census false r = _
    rw [interval_count s a.1,a.2.1,b.1]
  · change count s true (rows s) + census true r = _
    rw [interval_count s a.1,a.2.2,b.2]

private theorem row0 : Checked root0 3136 1176 := by
  unfold Checked
  decide +kernel

private theorem row1 : Checked root1 3650 1039 := by
  unfold Checked
  decide +kernel

private theorem row2 : Checked root2 973 0 := by
  unfold Checked
  decide +kernel

private theorem row3 : Checked root3 1292 0 := by
  unfold Checked
  decide +kernel

private theorem row4 : Checked root4 8086 3081 := by
  unfold Checked
  decide +kernel

private theorem row5 : Checked root5 9464 2722 := by
  unfold Checked
  decide +kernel

private theorem row6 : Checked root6 9464 3237 := by
  unfold Checked
  decide +kernel

private theorem row7 : Checked root7 973 357 := by
  unfold Checked
  decide +kernel

private theorem row8 : Checked root8 1292 333 := by
  unfold Checked
  decide +kernel

private theorem row9 : Checked root9 1123 405 := by
  unfold Checked
  decide +kernel

private theorem row10 : Checked root10 3136 1176 := by
  unfold Checked
  decide +kernel

private theorem row11 : Checked root11 4225 1191 := by
  unfold Checked
  decide +kernel

private theorem row12 : Checked root12 3650 959 := by
  unfold Checked
  decide +kernel

private theorem row13 : Checked root13 4368 0 := by
  unfold Checked
  decide +kernel

private theorem row14 : Checked root14 5915 0 := by
  unfold Checked
  decide +kernel

private theorem row15 : Checked root15 5915 0 := by
  unfold Checked
  decide +kernel

private theorem row16 : Checked root16 8086 3081 := by
  unfold Checked
  decide +kernel

private theorem row17 : Checked root17 9464 2722 := by
  unfold Checked
  decide +kernel

private theorem row18 : Checked root18 9464 2722 := by
  unfold Checked
  decide +kernel

private theorem row19 : Checked root19 9464 3237 := by
  unfold Checked
  decide +kernel

private theorem row20 : Checked root20 3136 1176 := by
  unfold Checked
  decide +kernel

private theorem row21 : Checked root21 4225 1100 := by
  unfold Checked
  decide +kernel

private theorem row22 : Checked root22 3650 1039 := by
  unfold Checked
  decide +kernel

private theorem row23 : Checked root23 3650 1346 := by
  unfold Checked
  decide +kernel

private theorem row24 : Checked root24 3136 1176 := by
  unfold Checked
  decide +kernel

private theorem row25 : Checked root25 4225 1191 := by
  unfold Checked
  decide +kernel

private theorem row26 : Checked root26 4225 1534 := by
  unfold Checked
  decide +kernel

private theorem row27 : Checked root27 3650 1232 := by
  unfold Checked
  decide +kernel

private theorem row28 : Checked root28 8086 3081 := by
  unfold Checked
  decide +kernel

private theorem row29 : Checked root29 11011 3406 := by
  unfold Checked
  decide +kernel

private theorem row30 : Checked root30 9464 2722 := by
  unfold Checked
  decide +kernel

private theorem row31 : Checked root31 9464 2509 := by
  unfold Checked
  decide +kernel

private theorem row32 : Checked root32 4368 0 := by
  unfold Checked
  decide +kernel

private theorem row33 : Checked root33 5915 0 := by
  unfold Checked
  decide +kernel

private theorem row34 : Checked root34 5915 0 := by
  unfold Checked
  decide +kernel

private theorem row35 : Checked root35 5915 0 := by
  unfold Checked
  decide +kernel

private theorem row36 : Checked root36 8086 3081 := by
  unfold Checked
  decide +kernel

private theorem row37 : Checked root37 9464 2722 := by
  unfold Checked
  decide +kernel

private theorem row38 : Checked root38 9464 2722 := by
  unfold Checked
  decide +kernel

private theorem row39 : Checked root39 9464 3237 := by
  unfold Checked
  decide +kernel

private theorem row40 : Checked root40 9464 3237 := by
  unfold Checked
  decide +kernel

private theorem row41 : Checked root41 14950 5745 := by
  unfold Checked
  decide +kernel

private theorem row42 : Checked root42 17550 5075 := by
  unfold Checked
  decide +kernel

private theorem row43 : Checked root43 17550 5530 := by
  unfold Checked
  decide +kernel

private theorem row44 : Checked root44 17550 6045 := by
  unfold Checked
  decide +kernel

private theorem row45 : Checked root45 17550 6625 := by
  unfold Checked
  decide +kernel

private theorem row46 : Checked root46 3136 1176 := by
  unfold Checked
  decide +kernel

private theorem row47 : Checked root47 4225 1100 := by
  unfold Checked
  decide +kernel

private theorem row48 : Checked root48 4225 1100 := by
  unfold Checked
  decide +kernel

private theorem row49 : Checked root49 3650 1346 := by
  unfold Checked
  decide +kernel

private theorem row50 : Checked root50 3650 1346 := by
  unfold Checked
  decide +kernel

private theorem row51 : Checked root51 3136 1176 := by
  unfold Checked
  decide +kernel

private theorem row52 : Checked root52 4225 1191 := by
  unfold Checked
  decide +kernel

private theorem row53 : Checked root53 4225 1534 := by
  unfold Checked
  decide +kernel

private theorem row54 : Checked root54 3650 959 := by
  unfold Checked
  decide +kernel

private theorem row55 : Checked root55 3650 1232 := by
  unfold Checked
  decide +kernel

private theorem row56 : Checked root56 4368 1651 := by
  unfold Checked
  decide +kernel

private theorem row57 : Checked root57 5915 1547 := by
  unfold Checked
  decide +kernel

private theorem row58 : Checked root58 5096 1586 := by
  unfold Checked
  decide +kernel

private theorem row59 : Checked root59 5915 1820 := by
  unfold Checked
  decide +kernel

private theorem row60 : Checked root60 5096 1893 := by
  unfold Checked
  decide +kernel

private theorem row61 : Checked root61 8086 3081 := by
  unfold Checked
  decide +kernel

private theorem row62 : Checked root62 11011 2891 := by
  unfold Checked
  decide +kernel

private theorem row63 : Checked root63 11011 3713 := by
  unfold Checked
  decide +kernel

private theorem row64 : Checked root64 9464 2509 := by
  unfold Checked
  decide +kernel

private theorem row65 : Checked root65 9464 3237 := by
  unfold Checked
  decide +kernel

private theorem row66 : Checked root66 8086 3081 := by
  unfold Checked
  decide +kernel

private theorem row67 : Checked root67 11011 3133 := by
  unfold Checked
  decide +kernel

private theorem row68 : Checked root68 9464 2509 := by
  unfold Checked
  decide +kernel

private theorem row69 : Checked root69 11011 3713 := by
  unfold Checked
  decide +kernel

private theorem row70 : Checked root70 9464 2964 := by
  unfold Checked
  decide +kernel

private theorem row71 : Checked root71 8086 3081 := by
  unfold Checked
  decide +kernel

private theorem row72 : Checked root72 11011 3406 := by
  unfold Checked
  decide +kernel

private theorem row73 : Checked root73 11011 3133 := by
  unfold Checked
  decide +kernel

private theorem row74 : Checked root74 9464 2722 := by
  unfold Checked
  decide +kernel

private theorem row75 : Checked root75 9464 2509 := by
  unfold Checked
  decide +kernel

private theorem row76 : Checked root76 4368 0 := by
  unfold Checked
  decide +kernel

private theorem row77 : Checked root77 5915 0 := by
  unfold Checked
  decide +kernel

private theorem row78 : Checked root78 5915 0 := by
  unfold Checked
  decide +kernel

private theorem row79 : Checked root79 5915 0 := by
  unfold Checked
  decide +kernel

private theorem row80 : Checked root80 5915 0 := by
  unfold Checked
  decide +kernel

private theorem row81 : Checked root81 14950 0 := by
  unfold Checked
  decide +kernel

private theorem row82 : Checked root82 20475 0 := by
  unfold Checked
  decide +kernel

private theorem row83 : Checked root83 20475 0 := by
  unfold Checked
  decide +kernel

private theorem row84 : Checked root84 20475 0 := by
  unfold Checked
  decide +kernel

private theorem row85 : Checked root85 20475 0 := by
  unfold Checked
  decide +kernel

private theorem row86 : Checked root86 8086 3081 := by
  unfold Checked
  decide +kernel

private theorem row87 : Checked root87 9464 2722 := by
  unfold Checked
  decide +kernel

private theorem row88 : Checked root88 9464 2722 := by
  unfold Checked
  decide +kernel

private theorem row89 : Checked root89 9464 2722 := by
  unfold Checked
  decide +kernel

private theorem row90 : Checked root90 9464 3237 := by
  unfold Checked
  decide +kernel

private theorem row91 : Checked root91 9464 3237 := by
  unfold Checked
  decide +kernel

private theorem row92 : Checked root92 3136 1176 := by
  unfold Checked
  decide +kernel

private theorem row93 : Checked root93 4225 1100 := by
  unfold Checked
  decide +kernel

private theorem row94 : Checked root94 4225 1100 := by
  unfold Checked
  decide +kernel

private theorem row95 : Checked root95 3650 1039 := by
  unfold Checked
  decide +kernel

private theorem row96 : Checked root96 3650 1346 := by
  unfold Checked
  decide +kernel

private theorem row97 : Checked root97 3650 1346 := by
  unfold Checked
  decide +kernel

private theorem row98 : Checked root98 3136 1176 := by
  unfold Checked
  decide +kernel

private theorem row99 : Checked root99 4225 1191 := by
  unfold Checked
  decide +kernel

private theorem row100 : Checked root100 4225 1191 := by
  unfold Checked
  decide +kernel

private theorem row101 : Checked root101 4225 1534 := by
  unfold Checked
  decide +kernel

private theorem row102 : Checked root102 3650 959 := by
  unfold Checked
  decide +kernel

private theorem row103 : Checked root103 3650 1232 := by
  unfold Checked
  decide +kernel

private theorem row104 : Checked root104 8086 3081 := by
  unfold Checked
  decide +kernel

private theorem row105 : Checked root105 11011 2891 := by
  unfold Checked
  decide +kernel

private theorem row106 : Checked root106 9464 2722 := by
  unfold Checked
  decide +kernel

private theorem row107 : Checked root107 9464 2722 := by
  unfold Checked
  decide +kernel

private theorem row108 : Checked root108 9464 3237 := by
  unfold Checked
  decide +kernel

private theorem row109 : Checked root109 9464 3544 := by
  unfold Checked
  decide +kernel

private theorem row110 : Checked root110 8086 3081 := by
  unfold Checked
  decide +kernel

private theorem row111 : Checked root111 11011 3133 := by
  unfold Checked
  decide +kernel

private theorem row112 : Checked root112 11011 4056 := by
  unfold Checked
  decide +kernel

private theorem row113 : Checked root113 9464 2722 := by
  unfold Checked
  decide +kernel

private theorem row114 : Checked root114 11011 4056 := by
  unfold Checked
  decide +kernel

private theorem row115 : Checked root115 9464 3237 := by
  unfold Checked
  decide +kernel

private theorem row116 : Checked root116 8086 3081 := by
  unfold Checked
  decide +kernel

private theorem row117 : Checked root117 11011 3406 := by
  unfold Checked
  decide +kernel

private theorem row118 : Checked root118 9464 2722 := by
  unfold Checked
  decide +kernel

private theorem row119 : Checked root119 11011 4056 := by
  unfold Checked
  decide +kernel

private theorem row120 : Checked root120 9464 3237 := by
  unfold Checked
  decide +kernel

private theorem row121 : Checked root121 9464 2964 := by
  unfold Checked
  decide +kernel

private theorem row122 : Checked root122 8086 3081 := by
  unfold Checked
  decide +kernel

private theorem row123 : Checked root123 11011 3406 := by
  unfold Checked
  decide +kernel

private theorem row124 : Checked root124 11011 3133 := by
  unfold Checked
  decide +kernel

private theorem row125 : Checked root125 9464 2722 := by
  unfold Checked
  decide +kernel

private theorem row126 : Checked root126 9464 2509 := by
  unfold Checked
  decide +kernel

private theorem row127 : Checked root127 9464 2509 := by
  unfold Checked
  decide +kernel

private theorem row128 : Checked root128 4368 0 := by
  unfold Checked
  decide +kernel

private theorem row129 : Checked root129 5915 0 := by
  unfold Checked
  decide +kernel

private theorem row130 : Checked root130 5915 0 := by
  unfold Checked
  decide +kernel

private theorem row131 : Checked root131 5915 0 := by
  unfold Checked
  decide +kernel

private theorem row132 : Checked root132 5915 0 := by
  unfold Checked
  decide +kernel

private theorem row133 : Checked root133 5915 0 := by
  unfold Checked
  decide +kernel

private theorem row134 : Checked root134 14950 5745 := by
  unfold Checked
  decide +kernel

private theorem row135 : Checked root135 20475 6950 := by
  unfold Checked
  decide +kernel

private theorem row136 : Checked root136 17550 6045 := by
  unfold Checked
  decide +kernel

private theorem row137 : Checked root137 17550 5075 := by
  unfold Checked
  decide +kernel

private theorem row138 : Checked root138 17550 5075 := by
  unfold Checked
  decide +kernel

private theorem row139 : Checked root139 17550 4675 := by
  unfold Checked
  decide +kernel

private theorem totals : Counts roots 1135036 300292 :=
  add row0 (add row1 (add row2 (add row3 (add row4 (add row5 (add row6 (add row7 (add row8 (add row9 (add row10 (add row11 (add row12 (add row13 (add row14 (add row15 (add row16 (add row17 (add row18 (add row19 (add row20 (add row21 (add row22 (add row23 (add row24 (add row25 (add row26 (add row27 (add row28 (add row29 (add row30 (add row31 (add row32 (add row33 (add row34 (add row35 (add row36 (add row37 (add row38 (add row39 (add row40 (add row41 (add row42 (add row43 (add row44 (add row45 (add row46 (add row47 (add row48 (add row49 (add row50 (add row51 (add row52 (add row53 (add row54 (add row55 (add row56 (add row57 (add row58 (add row59 (add row60 (add row61 (add row62 (add row63 (add row64 (add row65 (add row66 (add row67 (add row68 (add row69 (add row70 (add row71 (add row72 (add row73 (add row74 (add row75 (add row76 (add row77 (add row78 (add row79 (add row80 (add row81 (add row82 (add row83 (add row84 (add row85 (add row86 (add row87 (add row88 (add row89 (add row90 (add row91 (add row92 (add row93 (add row94 (add row95 (add row96 (add row97 (add row98 (add row99 (add row100 (add row101 (add row102 (add row103 (add row104 (add row105 (add row106 (add row107 (add row108 (add row109 (add row110 (add row111 (add row112 (add row113 (add row114 (add row115 (add row116 (add row117 (add row118 (add row119 (add row120 (add row121 (add row122 (add row123 (add row124 (add row125 (add row126 (add row127 (add row128 (add row129 (add row130 (add row131 (add row132 (add row133 (add row134 (add row135 (add row136 (add row137 (add row138 (add row139 (start))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- Counts with multiplicity. The last figure is the difference after
subtracting the published residual-list length from the price survivors. -/
theorem layer_census :
    roots.length = 140 ∧
    (roots.map fun s => (s.p,s.a.a,s.a.b,s.a.c,s.a.d)).eraseDups.length = 30 ∧
    census false roots = 1135036 ∧ census true roots = 300292 ∧
    residual.length = 1028 ∧
    census false roots - census true roots - residual.length = 833716 := by
  have nr : residual.length = 1028 := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,totals.1,totals.2,nr,?_⟩
  rw [totals.1,totals.2,nr]

#print axioms layer_census
end Graviterra.Sieve
