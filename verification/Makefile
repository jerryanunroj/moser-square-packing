CXX ?= c++
PYTHON ?= python3
OPT ?= -O3

.PHONY: all cpp native proof verify verify-cpp test
all: cpp
cpp: expand check
expand: expand.cpp engine/geometry.hpp engine/lp.hpp engine/regions.hpp engine/types.hpp
	$(CXX) -std=c++20 $(OPT) -fno-fast-math -ffp-contract=off expand.cpp -o $@
check: check.cpp
	$(CXX) -std=c++17 $(OPT) check.cpp -o $@
native:
	cd lean && sh build-replay.sh
proof:
	cd lean && lake build Moser && lake env lean Audit.lean
verify: cpp native
	$(PYTHON) verify.py
verify-cpp: cpp
	$(PYTHON) verify.py --only cpp
test:
	$(PYTHON) test_pack.py
